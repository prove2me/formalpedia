-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.toll_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:44.677326+00:00
-- url     : https://prove2.me/submissions/d4990e3e-ba43-46f5-a3f7-9d5f776b68b7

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
import Definitions.hex_f2.hex_69.Def_OAIQ840LP008
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_65.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLt
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem one : Scale 1 1 false 1 1 := by simp [Scale, sgn]

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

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
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec99905_2041_1_350 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

omit [Big e] in
lemma mem_card :
    Fintype.card e.Memory = 2 * Fintype.card e.B := by
  rw [Fintype.card_sum, two_mul]

omit [Big e] in
lemma joint_card :
    Fintype.card e.JointIdx = 3 * Fintype.card e.B := by
  rw [Fintype.card_sum, mem_card]; omega

private theorem ec99905_2545_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2545_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_8 e ec_h0).2

private theorem ec99905_2545_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2545_1_10 e ec_h0).2.2

private theorem ec99905_2545_1_101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_2545_1_38 (ec99905_2545_1_46 e)) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2545_1_38 (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_19)

private theorem ec99905_2545_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2545_1_46 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2545_1_42 (ec99905_2545_1_46 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_2545_1_42 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_2545_1_42 ec99905_2545_1_26 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_2545_1_20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_2545_1_20 (ec99905_2545_1_17 e) (ec99905_2545_1_15 e ec_h0).1).1

private theorem ec99905_2545_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_124 (ec99905_2545_1_278 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6586800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6586800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6586800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)

private theorem ec99905_2545_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_2545_1_279 e)

private theorem ec99905_2545_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_118 (ec99905_2545_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_118 (ec99905_2545_1_126 e) (ec99905_2545_1_276 e) (ec99905_2545_1_281 e)

private theorem ec99905_2545_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_115 (ec99905_2545_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_115 (ec99905_2545_1_117 e) (ec99905_2545_1_275 e) (ec99905_2545_1_298 e)

private theorem ec99905_2545_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_110 (ec99905_2545_1_274 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_110 (ec99905_2545_1_45 e) (ec99905_2545_1_274 e) (ec99905_2545_1_299 e)

private theorem ec99905_2545_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_106 (ec99905_2545_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_106 (ec99905_2545_1_44 e) (ec99905_2545_1_272 e) (ec99905_2545_1_300 e)

private theorem ec99905_2545_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_104 (ec99905_2545_1_266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_104 (ec99905_2545_1_98 e) (ec99905_2545_1_266 e) (ec99905_2545_1_302 e)

private theorem ec99905_2545_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_99 (ec99905_2545_1_264 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_99 (ec99905_2545_1_128 e) (ec99905_2545_1_264 e) (ec99905_2545_1_303 e)

private theorem ec99905_2545_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_95 (ec99905_2545_1_263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_95 ec99905_2545_1_80 (ec99905_2545_1_263 e) (ec99905_2545_1_304 e)

private theorem ec99905_2545_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_89 (ec99905_2545_1_257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_89 ec99905_2545_1_92 (ec99905_2545_1_257 e) (ec99905_2545_1_305 e)

private theorem ec99905_2545_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_78 (ec99905_2545_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_78 (ec99905_2545_1_112 e) (ec99905_2545_1_254 e) (ec99905_2545_1_310 e)

private theorem ec99905_2545_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_75 (ec99905_2545_1_243 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_75 (ec99905_2545_1_142 e) (ec99905_2545_1_243 e) (ec99905_2545_1_312 e)

private theorem ec99905_2545_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_72) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_72 (ec99905_2545_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_72 ec99905_2545_1_13 (ec99905_2545_1_237 e) (ec99905_2545_1_317 e)

private theorem ec99905_2545_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) (Nat.mul (nat_lit 2) ec99905_2545_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_13 ec99905_2545_1_163 (nat_lit 2) (ec99905_2545_1_320 e)

private theorem ec99905_2545_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_70 (ec99905_2545_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_70 ec99905_2545_1_11 (ec99905_2545_1_224 e) (ec99905_2545_1_321 e)

private theorem ec99905_2545_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_168 → @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) ec99905_2545_1_160 ec99905_2545_1_168 (ec99905_2545_1_331 e)

private theorem ec99905_2545_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_59) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_59 (ec99905_2545_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_59 ec99905_2545_1_12 (ec99905_2545_1_199 e) (ec99905_2545_1_329 e)

private theorem ec99905_2545_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_2545_1_12) (Nat.mul (nat_lit 3) ec99905_2545_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_288 e ec99905_2545_1_12 ec99905_2545_1_159 (nat_lit 3) (ec99905_2545_1_335 e)

private theorem ec99905_2545_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_50 (ec99905_2545_1_191 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2545_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 ec99905_2545_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e ec99905_2545_1_50 ec99905_2545_1_14 (ec99905_2545_1_191 e) (ec99905_2545_1_337 e)

private theorem ec99905_2545_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_11 ec99905_2545_1_161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e ec99905_2545_1_27 ec99905_2545_1_11 ec99905_2545_1_162 ec99905_2545_1_161 (ec99905_2545_1_339 e)

private theorem ec99905_2545_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_37 (ec99905_2545_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_37 ec99905_2545_1_87 (ec99905_2545_1_171 e) (ec99905_2545_1_340 e)

private theorem ec99905_2545_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_200 → @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) ec99905_2545_1_149 ec99905_2545_1_200 (ec99905_2545_1_342 e)

private theorem ec99905_2545_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (ec99905_2545_1_55 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2545_1_124 ec99905_2545_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_283 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_18 (ec99905_2545_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_18 (ec99905_2545_1_55 e) (ec99905_2545_1_131 e) (ec99905_2545_1_350 e)

private theorem ec99905_2545_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e) ec99905_2545_1_7 (ec99905_2545_1_108 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_282 e ec99905_2545_1_7 ec99905_2545_1_26 (ec99905_2545_1_108 e) (ec99905_2545_1_356 e)

private theorem ec99905_2545_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) ec99905_2545_1_14 ec99905_2545_1_151 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_292 e (ec99905_2545_1_55 e) ec99905_2545_1_14 ec99905_2545_1_139 ec99905_2545_1_151 (ec99905_2545_1_355 e)

private theorem ec99905_2545_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6586800) ec99905_2545_1_124 (ec99905_2545_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2545_1_100 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2545_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_280 e (nat_lit 1) (ec99905_2545_1_100 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6586800)) (ec99905_2545_1_362 e)

private theorem ec99905_2545_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_193 → @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_291 e (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) ec99905_2545_1_130 ec99905_2545_1_193 (ec99905_2545_1_369 e)

private theorem ec99905_2545_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_2545_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_334 e (ec99905_2545_1_327 e)

private theorem ec99905_2545_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_160 ec99905_2545_1_168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_391 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec99905_2545_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) (Nat.add ec99905_2545_1_162 ec99905_2545_1_161) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_348 e (ec99905_2545_1_330 e)

private theorem ec99905_2545_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2545_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) (Nat.add ec99905_2545_1_139 ec99905_2545_1_151) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_365 e (ec99905_2545_1_341 e)

private theorem ec99905_2545_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2545_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2545_1_27 ec99905_2545_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_352 e (ec99905_2545_1_399 e)

private theorem ec99905_2545_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_149 ec99905_2545_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_421 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_2545_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2545_1_100 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2545_1_55 e) ec99905_2545_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2545_1_375 e (ec99905_2545_1_409 e)

private theorem ec99905_2545_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2545_1_279 e) (Nat.add ec99905_2545_1_130 ec99905_2545_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2545_1_426 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2545_1_93 e) (ec99905_2545_1_46 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_2545_1_101 e) ((by decide +kernel))).1 (ec99905_2545_1_183 e ec_h0))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_8828_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_8828_1_19 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10)

private theorem ec99905_8828_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_6 e ec_h0).2

private theorem ec99905_8828_1_30 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_6 e ec_h0).1

private theorem ec99905_8828_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).2

private theorem ec99905_8828_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).1

private theorem ec99905_8828_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_32 e ec_h0).2

private theorem ec99905_8828_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_32 e ec_h0).1

private theorem ec99905_8828_1_55 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_8828_1_86 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_72 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_8828_1_72 e)

private theorem ec99905_8828_1_102 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel))

private theorem ec99905_8828_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_8828_1_72 e)

private theorem ec99905_8828_1_114 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_8828_1_105 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_8828_1_105 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_8828_1_105

private theorem ec99905_8828_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_8828_1_50 (ec99905_8828_1_54 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_8828_1_50) (@Nat.cast Real Real.instNatCast (ec99905_8828_1_54 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_8828_1_50 (ec99905_8828_1_54 e)

private theorem ec99905_8828_1_159 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_8828_1_160 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_8828_1_161 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_8828_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_8828_1_54 e)) (@Nat.cast Real Real.instNatCast (ec99905_8828_1_1 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_8828_1_54 e) (ec99905_8828_1_1 e) (ec99905_8828_1_40 e ec_h0).2

private theorem ec99905_8828_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_111 e ec99905_8828_1_50 ((by decide +kernel))

private theorem ec99905_8828_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (ec99905_8828_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_8828_1_41 e ec_h0)

private theorem ec99905_8828_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_8828_1_61 (ec99905_8828_1_13 e) (ec99905_8828_1_41 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8828_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_111 e ec99905_8828_1_44 ((by decide +kernel))).2

private theorem ec99905_8828_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LE.le Real Real.instLE (ec99905_8828_1_66 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_8828_1_66 e) ec99905_8828_1_48 ((by decide +kernel))).2

private theorem ec99905_8828_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_190 e).2

private theorem ec99905_8828_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_197 e).2.1

private theorem ec99905_8828_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_198 e).2.1

private theorem ec99905_8828_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_196 e).2.1

private theorem ec99905_8828_1_228 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8828_1_222)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8828_1_222)) ec99905_8828_1_222) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_8828_1_222

private theorem ec99905_8828_1_233 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8828_1_222) :=
  ec99905_8828_1_228.1

private theorem ec99905_8828_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_190 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_8828_1_9 e)).1

private theorem ec99905_8828_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_227 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_227 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_8828_1_227 e)

private theorem ec99905_8828_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_255 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_8828_1_255 e)

private theorem ec99905_8828_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8828_1_252 e))) (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_8828_1_252 e)

private theorem ec99905_8828_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8828_1_252 e))) (ec99905_8828_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_271 e).2

private theorem ec99905_8828_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_271 e).1

private theorem ec99905_8828_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)

private theorem ec99905_8828_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_8828_1_95 (ec99905_8828_1_99 e)) (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8828_1_95 (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_8828_1_53)

private theorem ec99905_8828_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)

private theorem ec99905_8828_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)

private theorem ec99905_8828_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_302 e).2.2.2.2

private theorem ec99905_8828_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_303 e).2.2.2.2

private theorem ec99905_8828_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LE.le Real Real.instLE (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)

private theorem ec99905_8828_1_326 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8828_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec99905_8828_1_61)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_8828_1_216 ec99905_8828_1_61 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec99905_8828_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_325 e) ec99905_8828_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_325 e) ec99905_8828_1_96

private theorem ec99905_8828_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_252 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_8828_1_252 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_8828_1_66 e) ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1

private theorem ec99905_8828_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_386 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_57 ec99905_8828_1_356 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_395 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_8828_1_387

private theorem ec99905_8828_1_396 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_8828_1_387

private theorem ec99905_8828_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)

private theorem ec99905_8828_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) ec99905_8828_1_46 (ec99905_8828_1_372 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)

private theorem ec99905_8828_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)

private theorem ec99905_8828_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) (ec99905_8828_1_66 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8828_1_235 e) (ec99905_8828_1_66 e) Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8828_1_104 (ec99905_8828_1_66 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))

private theorem ec99905_8828_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_267 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_8828_1_267 e) (ec99905_8828_1_72 e) (ec99905_8828_1_33 e ec_h0) (ec99905_8828_1_273 e)

private theorem ec99905_8828_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_72 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_267 e) (ec99905_8828_1_72 e) (ec99905_8828_1_273 e) (ec99905_8828_1_33 e ec_h0)

private theorem ec99905_8828_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec99905_8828_1_99 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8828_1_250 e) (ec99905_8828_1_99 e) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8828_1_100 (ec99905_8828_1_99 e) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_8828_1_50))

private theorem ec99905_8828_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_75 (ec99905_8828_1_476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_75 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_75 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_552 e)

private theorem ec99905_8828_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_99 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_98 (ec99905_8828_1_99 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_8828_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_8828_1_98 ec99905_8828_1_61 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_8828_1_59))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_8828_1_59 (ec99905_8828_1_54 e) (ec99905_8828_1_40 e ec_h0).1).1

private theorem ec99905_8828_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_198 e).1 (ec99905_8828_1_512 e ec_h0)

private theorem ec99905_8828_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_335 e) ec99905_8828_1_246) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8828_1_335 e) ec99905_8828_1_246 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_8828_1_217 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

private theorem ec99905_8828_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_332 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_8828_1_314 e) (ec99905_8828_1_332 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_8828_1_201 e) (ec99905_8828_1_9 e))

private theorem ec99905_8828_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_331 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec99905_8828_1_229 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8828_1_229 e) ec99905_8828_1_61 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec99905_8828_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)

private theorem ec99905_8828_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_124 (ec99905_8828_1_641 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) (ec99905_8828_1_179 e ec_h0) (ec99905_8828_1_565 e ec_h0)

private theorem ec99905_8828_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_51 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)

private theorem ec99905_8828_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_51 (ec99905_8828_1_712 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)

private theorem ec99905_8828_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_51 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)

private theorem ec99905_8828_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_728 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_728 e)

private theorem ec99905_8828_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_728 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8828_1_728 e)

private theorem ec99905_8828_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_302 e).1 ((ec99905_8828_1_196 e).1 (ec99905_8828_1_512 e ec_h0)) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_303 e).1 (ec99905_8828_1_606 e ec_h0) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_27 ec99905_8828_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386

private theorem ec99905_8828_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)

private theorem ec99905_8828_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_8828_1_257 e) (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_8828_1_289 e) ((by decide +kernel))).1 (ec99905_8828_1_565 e ec_h0)

private theorem ec99905_8828_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) ec99905_8828_1_17 (ec99905_8828_1_304 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e)

private theorem ec99905_8828_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b : Real), (@LE.le Real Real.instLE (ec99905_8828_1_804 e) b → False) → @LT.lt Real Real.instLT b (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_8828_1_804 e)

private theorem ec99905_8828_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) ec99905_8828_1_122 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) ec99905_8828_1_218 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) (Nat.add ec99905_8828_1_122 ec99905_8828_1_218) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_728 e) ec99905_8828_1_122 ec99905_8828_1_218

private theorem ec99905_8828_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_312 e).2.2.2.2.2.2.1 (ec99905_8828_1_749 e ec_h0)

private theorem ec99905_8828_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_315 e).2.2.2.2.2.2.1 (ec99905_8828_1_750 e ec_h0)

private theorem ec99905_8828_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec99905_8828_1_402 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8828_1_402 e) ec99905_8828_1_61 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec99905_8828_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_314 e) → @LE.le Real Real.instLE (ec99905_8828_1_804 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_804 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_804 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_314 e) → @LE.le Real Real.instLE (ec99905_8828_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_804 e) → @LE.le Real Real.instLE (ec99905_8828_1_804 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_804 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_804 e))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)).2.2.2.2.2

private theorem ec99905_8828_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_56 (ec99905_8828_1_370 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_553 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e)

private theorem ec99905_8828_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_187 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_187 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_187 (ec99905_8828_1_901 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e)

private theorem ec99905_8828_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_916 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_916 e)

private theorem ec99905_8828_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_85 ec99905_8828_1_446 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)

private theorem ec99905_8828_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_22 ec99905_8828_1_151 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_553 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)

private theorem ec99905_8828_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_335 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_8828_1_524 e) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 10) (ec99905_8828_1_634 e) ((by decide +kernel))).1 (ec99905_8828_1_749 e ec_h0)

private theorem ec99905_8828_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_51 ec99905_8828_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_727 e ec99905_8828_1_23 (ec99905_8828_1_524 e) (ec99905_8828_1_360 e) (ec99905_8828_1_725 e)

private theorem ec99905_8828_1_994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_23 (ec99905_8828_1_360 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_23 (ec99905_8828_1_524 e) (ec99905_8828_1_360 e) (ec99905_8828_1_725 e)

private theorem ec99905_8828_1_1017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_52 ec99905_8828_1_270 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e)

private theorem ec99905_8828_1_1028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) (ec99905_8828_1_335 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_51 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_724 e (nat_lit 1) (ec99905_8828_1_335 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_8828_1_994 e)

private theorem ec99905_8828_1_1043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_28 ec99905_8828_1_155 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)

private theorem ec99905_8828_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_168 (ec99905_8828_1_831 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_168 (ec99905_8828_1_290 e) (ec99905_8828_1_831 e) (ec99905_8828_1_920 e)

private theorem ec99905_8828_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_682 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_8828_1_1043 e)

private theorem ec99905_8828_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_332 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_353 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_8828_1_332 e) (ec99905_8828_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_8828_1_72 e) (ec99905_8828_1_227 e) (ec99905_8828_1_257 e) (ec99905_8828_1_332 e) (ec99905_8828_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_8828_1_174 e (ec99905_8828_1_227 e)) (ec99905_8828_1_332 e) (ec99905_8828_1_398 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_8828_1_72 e) (ec99905_8828_1_227 e) (ec99905_8828_1_220 e) (ec99905_8828_1_336 e) (ec99905_8828_1_398 e) (ec99905_8828_1_86 e) (ec99905_8828_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_8828_1_72 e) ec99905_8828_1_61 (ec99905_8828_1_336 e) (ec99905_8828_1_336 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_8828_1_336 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_8828_1_227 e) (ec99905_8828_1_72 e) (ec99905_8828_1_336 e) (ec99905_8828_1_220 e) (ec99905_8828_1_398 e) (ec99905_8828_1_243 e) (ec99905_8828_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_8828_1_72 e) (ec99905_8828_1_336 e) ec99905_8828_1_61 (ec99905_8828_1_336 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_8828_1_336 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_8828_1_353 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_8828_1_53 (ec99905_8828_1_54 e)))

private theorem ec99905_8828_1_1087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_152 (ec99905_8828_1_791 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_152 (ec99905_8828_1_47 e) (ec99905_8828_1_791 e) (ec99905_8828_1_1048 e)

private theorem ec99905_8828_1_1100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1102 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_371 (ec99905_8828_1_1096 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4178047632588158428539520576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4178047632588158428539520576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4178047632588158428539520576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)

private theorem ec99905_8828_1_1105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1113 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_1104 e)

private theorem ec99905_8828_1_1116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_61 ec99905_8828_1_394 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1108 e ec99905_8828_1_61 ec99905_8828_1_394

private theorem ec99905_8828_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_390 (ec99905_8828_1_1118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290142196707511001997640128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290142196707511001997640128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290142196707511001997640128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)

private theorem ec99905_8828_1_1126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_1122 e)

private theorem ec99905_8828_1_1137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_337 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_337 e)

private theorem ec99905_8828_1_1140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_61 ec99905_8828_1_421 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1126 e ec99905_8828_1_61 ec99905_8828_1_421

private theorem ec99905_8828_1_1141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_119 (ec99905_8828_1_694 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_119 (ec99905_8828_1_280 e) (ec99905_8828_1_694 e) (ec99905_8828_1_1087 e)

private theorem ec99905_8828_1_1145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) (Nat.add ec99905_8828_1_83 ec99905_8828_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_728 e) (ec99905_8828_1_335 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_524 e)) ec99905_8828_1_83 ec99905_8828_1_137 (ec99905_8828_1_727 e (nat_lit 1) (ec99905_8828_1_335 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_8828_1_994 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8828_1_728 e) (ec99905_8828_1_524 e) ec99905_8828_1_128 (nat_lit 10) (ec99905_8828_1_724 e ec99905_8828_1_23 (ec99905_8828_1_524 e) (ec99905_8828_1_360 e) (ec99905_8828_1_725 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8828_1_524 e) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 9) (ec99905_8828_1_634 e))

private theorem ec99905_8828_1_1150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_432 (ec99905_8828_1_1147 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_61 ec99905_8828_1_452 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_452) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_61 ec99905_8828_1_452

private theorem ec99905_8828_1_1171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_324 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_8828_1_324 e).1 (ec99905_8828_1_512 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) (Nat.add ec99905_8828_1_178 ec99905_8828_1_215) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_257 e) (nat_lit 0) (ec99905_8828_1_64 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8828_1_414 e)) (ec99905_8828_1_415 e (nat_lit 1) (ec99905_8828_1_257 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_8828_1_795 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_414 e) ec99905_8828_1_178 ec99905_8828_1_215 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_414 e) ec99905_8828_1_149 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_414 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_99 e) (nat_lit 0) ec99905_8828_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_414 e)) (ec99905_8828_1_417 e ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e)) (ec99905_8828_1_565 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_414 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec99905_8828_1_99 e)) (ec99905_8828_1_257 e) ec99905_8828_1_141 ec99905_8828_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_414 e) (ec99905_8828_1_99 e) ec99905_8828_1_126 (nat_lit 200) (ec99905_8828_1_415 e ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e))) (ec99905_8828_1_417 e (nat_lit 1) (ec99905_8828_1_257 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_8828_1_795 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_8828_1_257 e) (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 0) (ec99905_8828_1_289 e))))))

private theorem ec99905_8828_1_1172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_238 ec99905_8828_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_238) (Nat.mul n ec99905_8828_1_518) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_238 ec99905_8828_1_518

private theorem ec99905_8828_1_1173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_37 ec99905_8828_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_37) (Nat.mul n ec99905_8828_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_37 ec99905_8828_1_699

private theorem ec99905_8828_1_1175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_451 (ec99905_8828_1_1166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_74 (ec99905_8828_1_462 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_74 (ec99905_8828_1_346 e) (ec99905_8828_1_462 e) (ec99905_8828_1_1141 e)

private theorem ec99905_8828_1_1190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_61 ec99905_8828_1_474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_474) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_61 ec99905_8828_1_474

private theorem ec99905_8828_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_238 ec99905_8828_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_238) (Nat.mul n ec99905_8828_1_519) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_238 ec99905_8828_1_519

private theorem ec99905_8828_1_1192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_37 ec99905_8828_1_707 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_37) (Nat.mul n ec99905_8828_1_707) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_37 ec99905_8828_1_707

private theorem ec99905_8828_1_1194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_45 (ec99905_8828_1_374 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_45 ec99905_8828_1_61 (ec99905_8828_1_374 e) (ec99905_8828_1_1189 e)

private theorem ec99905_8828_1_1197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) ec99905_8828_1_18 (ec99905_8828_1_166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_919 e ec99905_8828_1_18 (ec99905_8828_1_252 e) (ec99905_8828_1_166 e) (ec99905_8828_1_1194 e)

private theorem ec99905_8828_1_1200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_365 (ec99905_8828_1_1092 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_365 (ec99905_8828_1_331 e) (ec99905_8828_1_1092 e) (ec99905_8828_1_1102 e)

private theorem ec99905_8828_1_1201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_384 (ec99905_8828_1_1098 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_384 (ec99905_8828_1_331 e) (ec99905_8828_1_1098 e) (ec99905_8828_1_1124 e)

private theorem ec99905_8828_1_1202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_419 (ec99905_8828_1_1144 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_419 ec99905_8828_1_31 (ec99905_8828_1_1144 e) (ec99905_8828_1_1154 e)

private theorem ec99905_8828_1_1203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_438 (ec99905_8828_1_1149 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_438 ec99905_8828_1_31 (ec99905_8828_1_1149 e) (ec99905_8828_1_1177 e)

private theorem ec99905_8828_1_1204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_357 (ec99905_8828_1_1079 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_357 (ec99905_8828_1_695 e) (ec99905_8828_1_1079 e) (ec99905_8828_1_1200 e)

private theorem ec99905_8828_1_1205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_373 (ec99905_8828_1_1089 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_373 (ec99905_8828_1_695 e) (ec99905_8828_1_1089 e) (ec99905_8828_1_1201 e)

private theorem ec99905_8828_1_1206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_411 ec99905_8828_1_37 (ec99905_8828_1_1139 e) (ec99905_8828_1_1202 e)

private theorem ec99905_8828_1_1207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_411 (ec99905_8828_1_1139 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_411 ec99905_8828_1_37 (ec99905_8828_1_1139 e) (ec99905_8828_1_1202 e)

private theorem ec99905_8828_1_1208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_345 (ec99905_8828_1_1065 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_345 (ec99905_8828_1_804 e) (ec99905_8828_1_1065 e) (ec99905_8828_1_1204 e)

private theorem ec99905_8828_1_1209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_804 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_345) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_345 (ec99905_8828_1_804 e) (ec99905_8828_1_1065 e) (ec99905_8828_1_1204 e)

private theorem ec99905_8828_1_1210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_422 (ec99905_8828_1_1146 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_422 ec99905_8828_1_37 (ec99905_8828_1_1146 e) (ec99905_8828_1_1203 e)

private theorem ec99905_8828_1_1211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_422) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_422 ec99905_8828_1_37 (ec99905_8828_1_1146 e) (ec99905_8828_1_1203 e)

private theorem ec99905_8828_1_1212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_364 (ec99905_8828_1_1085 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_364 (ec99905_8828_1_47 e) (ec99905_8828_1_1085 e) (ec99905_8828_1_1205 e)

private theorem ec99905_8828_1_1213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_334 (ec99905_8828_1_1053 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_334 (ec99905_8828_1_252 e) (ec99905_8828_1_1053 e) (ec99905_8828_1_1208 e)

private theorem ec99905_8828_1_1214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_391 (ec99905_8828_1_1136 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_391 ec99905_8828_1_34 (ec99905_8828_1_1136 e) (ec99905_8828_1_1207 e)

private theorem ec99905_8828_1_1215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) (Nat.add ec99905_8828_1_617 ec99905_8828_1_619) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_695 e) (ec99905_8828_1_331 e) ec99905_8828_1_617 ec99905_8828_1_619 (ec99905_8828_1_1100 e ec99905_8828_1_357 (ec99905_8828_1_695 e) (ec99905_8828_1_1079 e) (ec99905_8828_1_1200 e)) (ec99905_8828_1_1100 e ec99905_8828_1_365 (ec99905_8828_1_331 e) (ec99905_8828_1_1092 e) (ec99905_8828_1_1102 e))

private theorem ec99905_8828_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_38 ec99905_8828_1_467 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_700 ec99905_8828_1_467) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e ec99905_8828_1_69 ec99905_8828_1_38 ec99905_8828_1_700 ec99905_8828_1_467 (ec99905_8828_1_1173 e (nat_lit 1) (ec99905_8828_1_1206 e))

private theorem ec99905_8828_1_1217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_31 ec99905_8828_1_703 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_701 ec99905_8828_1_703) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e ec99905_8828_1_68 ec99905_8828_1_31 ec99905_8828_1_701 ec99905_8828_1_703 (ec99905_8828_1_1173 e (nat_lit 3) (ec99905_8828_1_1206 e))

private theorem ec99905_8828_1_1218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_804 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_358 (ec99905_8828_1_804 e) (ec99905_8828_1_1069 e) (ec99905_8828_1_1212 e)

private theorem ec99905_8828_1_1219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_358 (ec99905_8828_1_1069 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_358 (ec99905_8828_1_804 e) (ec99905_8828_1_1069 e) (ec99905_8828_1_1212 e)

private theorem ec99905_8828_1_1220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_804 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_358) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_358 (ec99905_8828_1_804 e) (ec99905_8828_1_1069 e) (ec99905_8828_1_1212 e)

private theorem ec99905_8828_1_1221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_412 ec99905_8828_1_34 (ec99905_8828_1_1143 e) (ec99905_8828_1_1210 e)

private theorem ec99905_8828_1_1222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_412 ec99905_8828_1_34 (ec99905_8828_1_1143 e) (ec99905_8828_1_1210 e)

private theorem ec99905_8828_1_1223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_412 (ec99905_8828_1_1143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_412 ec99905_8828_1_34 (ec99905_8828_1_1143 e) (ec99905_8828_1_1210 e)

private theorem ec99905_8828_1_1224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_290 e) ec99905_8828_1_587 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_591 ec99905_8828_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1107 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_591 ec99905_8828_1_587 (ec99905_8828_1_1103 e ec99905_8828_1_334 (ec99905_8828_1_252 e) (ec99905_8828_1_1053 e) (ec99905_8828_1_1208 e))

private theorem ec99905_8828_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_328 (ec99905_8828_1_286 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (Nat.add ec99905_8828_1_450 ec99905_8828_1_436) ec99905_8828_1_328 (ec99905_8828_1_286 e) (Nat.add ec99905_8828_1_170 ec99905_8828_1_200) (ec99905_8828_1_136 ec99905_8828_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_8828_1_678 e) ec99905_8828_1_110 ec99905_8828_1_256 ec99905_8828_1_170 ec99905_8828_1_200 (ec99905_8828_1_682 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (ec99905_8828_1_688 e ec99905_8828_1_238 ec99905_8828_1_186 (nat_lit 64) (ec99905_8828_1_682 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e)))) (ec99905_8828_1_685 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8828_1_691 e ec99905_8828_1_450 ec99905_8828_1_436 Bool.true Bool.true (ec99905_8828_1_691 e ec99905_8828_1_213 ec99905_8828_1_343 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_184 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_171 (nat_lit 0) (ec99905_8828_1_685 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_8828_1_678 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_8828_1_692 e ec99905_8828_1_323 Bool.true (nat_lit 63) (ec99905_8828_1_690 e ec99905_8828_1_253 ec99905_8828_1_90 ec99905_8828_1_205 ec99905_8828_1_177 (ec99905_8828_1_687 e ec99905_8828_1_238 ec99905_8828_1_182 (nat_lit 10) (ec99905_8828_1_685 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e))) (ec99905_8828_1_688 e ec99905_8828_1_61 ec99905_8828_1_142 (nat_lit 7) (ec99905_8828_1_1055 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (Nat.add ec99905_8828_1_148 ec99905_8828_1_120) ec99905_8828_1_253 ec99905_8828_1_90 (Nat.mul (nat_lit 10) ec99905_8828_1_117) (Nat.mul (nat_lit 7) ec99905_8828_1_88) (ec99905_8828_1_396 ec99905_8828_1_238 ec99905_8828_1_117 (nat_lit 10) (ec99905_8828_1_388 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_395 ec99905_8828_1_61 ec99905_8828_1_88 (nat_lit 7) (ec99905_8828_1_385 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_8828_1_387 ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_148 ec99905_8828_1_120 (ec99905_8828_1_395 ec99905_8828_1_238 ec99905_8828_1_121 (nat_lit 100) (ec99905_8828_1_385 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_396 ec99905_8828_1_61 ec99905_8828_1_87 (nat_lit 70) (ec99905_8828_1_388 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_8828_1_691 e ec99905_8828_1_342 ec99905_8828_1_193 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_317 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_107 (ec99905_8828_1_286 e) ec99905_8828_1_169 ec99905_8828_1_203 (ec99905_8828_1_687 e ec99905_8828_1_61 ec99905_8828_1_157 (nat_lit 100000) (ec99905_8828_1_685 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_8828_1_1043 e))) (ec99905_8828_1_682 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (Nat.add ec99905_8828_1_301 ec99905_8828_1_299) ec99905_8828_1_107 (ec99905_8828_1_286 e) (Nat.mul (nat_lit 100000) ec99905_8828_1_116) (ec99905_8828_1_97 ec99905_8828_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_8828_1_552 e) ec99905_8828_1_61 ec99905_8828_1_116 (nat_lit 100000) (ec99905_8828_1_547 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_549 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_8828_1_552 e) ec99905_8828_1_301 ec99905_8828_1_299 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_8828_1_552 e) ec99905_8828_1_287 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_552 e) ec99905_8828_1_105 (ec99905_8828_1_93 e) ec99905_8828_1_146 ec99905_8828_1_167 (ec99905_8828_1_554 e ec99905_8828_1_61 ec99905_8828_1_113 (nat_lit 100) (ec99905_8828_1_549 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_547 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e)) (ec99905_8828_1_114 ec99905_8828_1_245 (ec99905_8828_1_93 e) (ec99905_8828_1_114 ec99905_8828_1_222 ec99905_8828_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_8828_1_222 ec99905_8828_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_8828_1_222 ec99905_8828_1_61 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_8828_1_245 ec99905_8828_1_222 ec99905_8828_1_228.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_8828_1_232 (ec99905_8828_1_66 e) (ec99905_8828_1_30 e ec_h0) ec99905_8828_1_233)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_8828_1_552 e) (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_183 ec99905_8828_1_150 (ec99905_8828_1_554 e (ec99905_8828_1_93 e) ec99905_8828_1_173 (nat_lit 1000) (ec99905_8828_1_549 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e))) (ec99905_8828_1_547 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (ec99905_8828_1_209 e)))))) (ec99905_8828_1_692 e ec99905_8828_1_172 Bool.true (nat_lit 999551) (ec99905_8828_1_690 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_678 e)) (ec99905_8828_1_1055 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_8828_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_38 ec99905_8828_1_482 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_715 ec99905_8828_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e ec99905_8828_1_69 ec99905_8828_1_38 ec99905_8828_1_715 ec99905_8828_1_482 (ec99905_8828_1_1192 e (nat_lit 1) (ec99905_8828_1_1211 e))

private theorem ec99905_8828_1_1227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_320 (ec99905_8828_1_290 e) (ec99905_8828_1_1047 e) (ec99905_8828_1_1213 e)

private theorem ec99905_8828_1_1228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_320 (ec99905_8828_1_1047 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_320 (ec99905_8828_1_290 e) (ec99905_8828_1_1047 e) (ec99905_8828_1_1213 e)

private theorem ec99905_8828_1_1229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_320) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_320 (ec99905_8828_1_290 e) (ec99905_8828_1_1047 e) (ec99905_8828_1_1213 e)

private theorem ec99905_8828_1_1230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_31 ec99905_8828_1_709 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_714 ec99905_8828_1_709) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e ec99905_8828_1_68 ec99905_8828_1_31 ec99905_8828_1_714 ec99905_8828_1_709 (ec99905_8828_1_1192 e (nat_lit 3) (ec99905_8828_1_1211 e))

private theorem ec99905_8828_1_1231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101) (ec99905_8828_1_286 e) ec99905_8828_1_328 (ec99905_8828_1_55 (nat_lit 64) (ec99905_8828_1_252 e) ec99905_8828_1_61 ((ec99905_8828_1_197 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_232 (ec99905_8828_1_66 e) ec99905_8828_1_233 (ec99905_8828_1_30 e ec_h0)))) (ec99905_8828_1_1225 e ec_h0)

private theorem ec99905_8828_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_8828_1_252 e) ec99905_8828_1_101 (ec99905_8828_1_1231 e ec_h0)

private theorem ec99905_8828_1_1233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_695 e) (ec99905_8828_1_331 e)) (Nat.add ec99905_8828_1_644 ec99905_8828_1_655) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_695 e) (ec99905_8828_1_331 e) ec99905_8828_1_644 ec99905_8828_1_655 (ec99905_8828_1_1121 e ec99905_8828_1_373 (ec99905_8828_1_695 e) (ec99905_8828_1_1089 e) (ec99905_8828_1_1201 e)) (ec99905_8828_1_1121 e ec99905_8828_1_384 (ec99905_8828_1_331 e) (ec99905_8828_1_1098 e) (ec99905_8828_1_1124 e))

private theorem ec99905_8828_1_1234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_153 ec99905_8828_1_908 → @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_684 ec99905_8828_1_908) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_34 ec99905_8828_1_153 ec99905_8828_1_684 ec99905_8828_1_908 (ec99905_8828_1_1150 e ec99905_8828_1_391 ec99905_8828_1_34 (ec99905_8828_1_1136 e) (ec99905_8828_1_1207 e))

private theorem ec99905_8828_1_1235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_785 e) ec99905_8828_1_876 → @Eq Real (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_629 ec99905_8828_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) ec99905_8828_1_629 ec99905_8828_1_876 (ec99905_8828_1_1218 e)

private theorem ec99905_8828_1_1236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_109 e) ec99905_8828_1_379 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_583 ec99905_8828_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1113 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_583 ec99905_8828_1_379 (ec99905_8828_1_1227 e)

private theorem ec99905_8828_1_1237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_348 (ec99905_8828_1_1064 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_348 (ec99905_8828_1_252 e) (ec99905_8828_1_1064 e) (ec99905_8828_1_1219 e)

private theorem ec99905_8828_1_1238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_348 (ec99905_8828_1_252 e) (ec99905_8828_1_1064 e) (ec99905_8828_1_1219 e)

private theorem ec99905_8828_1_1239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_348) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_348 (ec99905_8828_1_252 e) (ec99905_8828_1_1064 e) (ec99905_8828_1_1219 e)

private theorem ec99905_8828_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_153 ec99905_8828_1_926 → @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_702 ec99905_8828_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_34 ec99905_8828_1_153 ec99905_8828_1_702 ec99905_8828_1_926 (ec99905_8828_1_1222 e)

private theorem ec99905_8828_1_1241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_383 (ec99905_8828_1_1117 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_383 (ec99905_8828_1_135 e) (ec99905_8828_1_1117 e) (ec99905_8828_1_1214 e)

private theorem ec99905_8828_1_1242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_383 (ec99905_8828_1_135 e) (ec99905_8828_1_1117 e) (ec99905_8828_1_1214 e)

private theorem ec99905_8828_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_383 (ec99905_8828_1_135 e) (ec99905_8828_1_1117 e) (ec99905_8828_1_1214 e)

private theorem ec99905_8828_1_1244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_310 (ec99905_8828_1_235 e) (ec99905_8828_1_1041 e) (ec99905_8828_1_1228 e)

private theorem ec99905_8828_1_1245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_310 (ec99905_8828_1_1041 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_310 (ec99905_8828_1_235 e) (ec99905_8828_1_1041 e) (ec99905_8828_1_1228 e)

private theorem ec99905_8828_1_1246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_310) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_310 (ec99905_8828_1_235 e) (ec99905_8828_1_1041 e) (ec99905_8828_1_1228 e)

private theorem ec99905_8828_1_1247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_389 (ec99905_8828_1_1138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_389 (ec99905_8828_1_135 e) (ec99905_8828_1_1138 e) (ec99905_8828_1_1223 e)

private theorem ec99905_8828_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_389 (ec99905_8828_1_135 e) (ec99905_8828_1_1138 e) (ec99905_8828_1_1223 e)

private theorem ec99905_8828_1_1249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_389 (ec99905_8828_1_135 e) (ec99905_8828_1_1138 e) (ec99905_8828_1_1223 e)

private theorem ec99905_8828_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_290 e) ec99905_8828_1_615 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_620 ec99905_8828_1_615) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_620 ec99905_8828_1_615 (ec99905_8828_1_1239 e)

private theorem ec99905_8828_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_91 e) ec99905_8828_1_459 → @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_581 ec99905_8828_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) ec99905_8828_1_581 ec99905_8828_1_459 (ec99905_8828_1_1244 e)

private theorem ec99905_8828_1_1252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_93 e) ec99905_8828_1_616 → @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_675 ec99905_8828_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) ec99905_8828_1_675 ec99905_8828_1_616 (ec99905_8828_1_1243 e)

private theorem ec99905_8828_1_1253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_34 ec99905_8828_1_677 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_673 ec99905_8828_1_677) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_135 e) ec99905_8828_1_34 ec99905_8828_1_673 ec99905_8828_1_677 (ec99905_8828_1_1242 e)

private theorem ec99905_8828_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_333) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_333 (ec99905_8828_1_290 e) (ec99905_8828_1_1052 e) (ec99905_8828_1_1237 e)

private theorem ec99905_8828_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_333 (ec99905_8828_1_1052 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_333 (ec99905_8828_1_290 e) (ec99905_8828_1_1052 e) (ec99905_8828_1_1237 e)

private theorem ec99905_8828_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_333) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_333 (ec99905_8828_1_290 e) (ec99905_8828_1_1052 e) (ec99905_8828_1_1237 e)

private theorem ec99905_8828_1_1257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_292 (ec99905_8828_1_1029 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_292 (ec99905_8828_1_325 e) (ec99905_8828_1_1029 e) (ec99905_8828_1_1245 e)

private theorem ec99905_8828_1_1258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_292) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_292 (ec99905_8828_1_325 e) (ec99905_8828_1_1029 e) (ec99905_8828_1_1245 e)

private theorem ec99905_8828_1_1259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_292) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_292 (ec99905_8828_1_325 e) (ec99905_8828_1_1029 e) (ec99905_8828_1_1245 e)

private theorem ec99905_8828_1_1260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_701 ec99905_8828_1_703) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1217 e (ec99905_8828_1_1152 e ec99905_8828_1_419 ec99905_8828_1_31 (ec99905_8828_1_1144 e) (ec99905_8828_1_1154 e))

private theorem ec99905_8828_1_1261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_375 (ec99905_8828_1_275 e) (ec99905_8828_1_1099 e) (ec99905_8828_1_1241 e)

private theorem ec99905_8828_1_1262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_275 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_375 (ec99905_8828_1_275 e) (ec99905_8828_1_1099 e) (ec99905_8828_1_1241 e)

private theorem ec99905_8828_1_1263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_375 (ec99905_8828_1_1099 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_375 (ec99905_8828_1_275 e) (ec99905_8828_1_1099 e) (ec99905_8828_1_1241 e)

private theorem ec99905_8828_1_1264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_93 e) ec99905_8828_1_609 → @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_696 ec99905_8828_1_609) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1181 e (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) ec99905_8828_1_696 ec99905_8828_1_609 (ec99905_8828_1_1248 e)

private theorem ec99905_8828_1_1265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_34 ec99905_8828_1_705 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_698 ec99905_8828_1_705) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_135 e) ec99905_8828_1_34 ec99905_8828_1_698 ec99905_8828_1_705 (ec99905_8828_1_1249 e)

private theorem ec99905_8828_1_1266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_714 ec99905_8828_1_709) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1230 e (ec99905_8828_1_1176 e ec99905_8828_1_438 ec99905_8828_1_31 (ec99905_8828_1_1149 e) (ec99905_8828_1_1177 e))

private theorem ec99905_8828_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_216 ec99905_8828_1_410 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_572 ec99905_8828_1_410) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_325 e) ec99905_8828_1_216 ec99905_8828_1_572 ec99905_8828_1_410 (ec99905_8828_1_1259 e)

private theorem ec99905_8828_1_1268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add ec99905_8828_1_248 ec99905_8828_1_224) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_921 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_248 ec99905_8828_1_224 (ec99905_8828_1_924 e ec99905_8828_1_61 ec99905_8828_1_242 (nat_lit 18446744073709551616) (ec99905_8828_1_917 e ec99905_8828_1_45 ec99905_8828_1_61 (ec99905_8828_1_374 e) (ec99905_8828_1_1189 e))) (ec99905_8828_1_918 e ec99905_8828_1_18 (ec99905_8828_1_252 e) (ec99905_8828_1_166 e) (ec99905_8828_1_1194 e)) (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_109 e) ec99905_8828_1_408 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_614 ec99905_8828_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1133 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_614 ec99905_8828_1_408 (ec99905_8828_1_1256 e)

private theorem ec99905_8828_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_274 e) ec99905_8828_1_779 → @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_569 ec99905_8828_1_779) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) ec99905_8828_1_569 ec99905_8828_1_779 (ec99905_8828_1_1258 e)

private theorem ec99905_8828_1_1271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_8828_1_381) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_923 e ec99905_8828_1_381 Bool.true (nat_lit 2) (ec99905_8828_1_1268 e ec_h0)

private theorem ec99905_8828_1_1272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_276 (ec99905_8828_1_1019 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_276 (ec99905_8828_1_250 e) (ec99905_8828_1_1019 e) (ec99905_8828_1_1257 e)

private theorem ec99905_8828_1_1273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_276) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_276 (ec99905_8828_1_250 e) (ec99905_8828_1_1019 e) (ec99905_8828_1_1257 e)

private theorem ec99905_8828_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_276) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_276 (ec99905_8828_1_250 e) (ec99905_8828_1_1019 e) (ec99905_8828_1_1257 e)

private theorem ec99905_8828_1_1275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_321 (ec99905_8828_1_235 e) (ec99905_8828_1_1046 e) (ec99905_8828_1_1255 e)

private theorem ec99905_8828_1_1276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_321 (ec99905_8828_1_1046 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_321 (ec99905_8828_1_235 e) (ec99905_8828_1_1046 e) (ec99905_8828_1_1255 e)

private theorem ec99905_8828_1_1277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_321) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_321 (ec99905_8828_1_235 e) (ec99905_8828_1_1046 e) (ec99905_8828_1_1255 e)

private theorem ec99905_8828_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_382 (ec99905_8828_1_275 e) (ec99905_8828_1_1120 e) (ec99905_8828_1_1247 e)

private theorem ec99905_8828_1_1279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_275 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_382 (ec99905_8828_1_275 e) (ec99905_8828_1_1120 e) (ec99905_8828_1_1247 e)

private theorem ec99905_8828_1_1280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_382 (ec99905_8828_1_1120 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_382 (ec99905_8828_1_275 e) (ec99905_8828_1_1120 e) (ec99905_8828_1_1247 e)

private theorem ec99905_8828_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_181 e) ec99905_8828_1_900 → @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_670 ec99905_8828_1_900) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) ec99905_8828_1_670 ec99905_8828_1_900 (ec99905_8828_1_1261 e)

private theorem ec99905_8828_1_1282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_132 e) ec99905_8828_1_544 → @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_564 ec99905_8828_1_544) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) ec99905_8828_1_564 ec99905_8828_1_544 (ec99905_8828_1_1273 e)

private theorem ec99905_8828_1_1283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_254 (ec99905_8828_1_402 e) (ec99905_8828_1_1002 e) (ec99905_8828_1_1272 e)

private theorem ec99905_8828_1_1284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_254 (ec99905_8828_1_1002 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_254 (ec99905_8828_1_402 e) (ec99905_8828_1_1002 e) (ec99905_8828_1_1272 e)

private theorem ec99905_8828_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_402 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_254 (ec99905_8828_1_402 e) (ec99905_8828_1_1002 e) (ec99905_8828_1_1272 e)

private theorem ec99905_8828_1_1286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_91 e) ec99905_8828_1_505 → @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_600 ec99905_8828_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) ec99905_8828_1_600 ec99905_8828_1_505 (ec99905_8828_1_1275 e)

private theorem ec99905_8828_1_1287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_361 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_363 (ec99905_8828_1_361 e) (ec99905_8828_1_1094 e) (ec99905_8828_1_1263 e)

private theorem ec99905_8828_1_1288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_363 (ec99905_8828_1_1094 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_363 (ec99905_8828_1_361 e) (ec99905_8828_1_1094 e) (ec99905_8828_1_1263 e)

private theorem ec99905_8828_1_1289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_363 (ec99905_8828_1_361 e) (ec99905_8828_1_1094 e) (ec99905_8828_1_1263 e)

private theorem ec99905_8828_1_1290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_305 (ec99905_8828_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_305 (ec99905_8828_1_325 e) (ec99905_8828_1_1038 e) (ec99905_8828_1_1276 e)

private theorem ec99905_8828_1_1291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_305 (ec99905_8828_1_325 e) (ec99905_8828_1_1038 e) (ec99905_8828_1_1276 e)

private theorem ec99905_8828_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_305) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_305 (ec99905_8828_1_325 e) (ec99905_8828_1_1038 e) (ec99905_8828_1_1276 e)

private theorem ec99905_8828_1_1293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_181 e) ec99905_8828_1_903 → @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_683 ec99905_8828_1_903) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) ec99905_8828_1_683 ec99905_8828_1_903 (ec99905_8828_1_1278 e)

private theorem ec99905_8828_1_1294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_430 e) ec99905_8828_1_734 → @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_541 ec99905_8828_1_734) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) ec99905_8828_1_541 ec99905_8828_1_734 (ec99905_8828_1_1285 e)

private theorem ec99905_8828_1_1295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_234 (ec99905_8828_1_99 e) (ec99905_8828_1_992 e) (ec99905_8828_1_1284 e)

private theorem ec99905_8828_1_1296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_99 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_234) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_234 (ec99905_8828_1_99 e) (ec99905_8828_1_992 e) (ec99905_8828_1_1284 e)

private theorem ec99905_8828_1_1297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_234 (ec99905_8828_1_992 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_234 (ec99905_8828_1_99 e) (ec99905_8828_1_992 e) (ec99905_8828_1_1284 e)

private theorem ec99905_8828_1_1298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_376 (ec99905_8828_1_361 e) (ec99905_8828_1_1114 e) (ec99905_8828_1_1280 e)

private theorem ec99905_8828_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_361 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_376 (ec99905_8828_1_361 e) (ec99905_8828_1_1114 e) (ec99905_8828_1_1280 e)

private theorem ec99905_8828_1_1300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_376 (ec99905_8828_1_1114 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_376 (ec99905_8828_1_361 e) (ec99905_8828_1_1114 e) (ec99905_8828_1_1280 e)

private theorem ec99905_8828_1_1301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_599 ec99905_8828_1_846) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) ec99905_8828_1_599 ec99905_8828_1_846 (ec99905_8828_1_1103 e ec99905_8828_1_345 (ec99905_8828_1_804 e) (ec99905_8828_1_1065 e) (ec99905_8828_1_1204 e)) (ec99905_8828_1_1215 e)

private theorem ec99905_8828_1_1302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_599 ec99905_8828_1_846) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1301 e (ec99905_8828_1_788 e)

private theorem ec99905_8828_1_1303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_216 ec99905_8828_1_448 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_592 ec99905_8828_1_448) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_325 e) ec99905_8828_1_216 ec99905_8828_1_592 ec99905_8828_1_448 (ec99905_8828_1_1291 e)

private theorem ec99905_8828_1_1304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_340 e) ec99905_8828_1_883 → @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_660 ec99905_8828_1_883) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) ec99905_8828_1_660 ec99905_8828_1_883 (ec99905_8828_1_1287 e)

private theorem ec99905_8828_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_274 e) ec99905_8828_1_813 → @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_596 ec99905_8828_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) ec99905_8828_1_596 ec99905_8828_1_813 (ec99905_8828_1_1292 e)

private theorem ec99905_8828_1_1306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_295 (ec99905_8828_1_1027 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_295 (ec99905_8828_1_250 e) (ec99905_8828_1_1027 e) (ec99905_8828_1_1290 e)

private theorem ec99905_8828_1_1307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_295) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_295 (ec99905_8828_1_250 e) (ec99905_8828_1_1027 e) (ec99905_8828_1_1290 e)

private theorem ec99905_8828_1_1308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_295) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_295 (ec99905_8828_1_250 e) (ec99905_8828_1_1027 e) (ec99905_8828_1_1290 e)

private theorem ec99905_8828_1_1309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_99 e)) (Nat.mul (nat_lit 3) ec99905_8828_1_532) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1108 e (ec99905_8828_1_99 e) ec99905_8828_1_532 (nat_lit 3) (ec99905_8828_1_1296 e)

private theorem ec99905_8828_1_1310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_347 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_355 (ec99905_8828_1_347 e) (ec99905_8828_1_1088 e) (ec99905_8828_1_1288 e)

private theorem ec99905_8828_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_347 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_355 (ec99905_8828_1_347 e) (ec99905_8828_1_1088 e) (ec99905_8828_1_1288 e)

private theorem ec99905_8828_1_1312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_355 (ec99905_8828_1_1088 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_355 (ec99905_8828_1_347 e) (ec99905_8828_1_1088 e) (ec99905_8828_1_1288 e)

private theorem ec99905_8828_1_1313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_66 e) ec99905_8828_1_439 → @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_537 ec99905_8828_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1113 e (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) ec99905_8828_1_537 ec99905_8828_1_439 (ec99905_8828_1_1295 e)

private theorem ec99905_8828_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_225) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_225 (ec99905_8828_1_280 e) (ec99905_8828_1_973 e) (ec99905_8828_1_1297 e)

private theorem ec99905_8828_1_1315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_225) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_225 (ec99905_8828_1_280 e) (ec99905_8828_1_973 e) (ec99905_8828_1_1297 e)

private theorem ec99905_8828_1_1316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_225 (ec99905_8828_1_973 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_225 (ec99905_8828_1_280 e) (ec99905_8828_1_973 e) (ec99905_8828_1_1297 e)

private theorem ec99905_8828_1_1317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_949) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_949 Bool.false (nat_lit 3) (ec99905_8828_1_1302 e)

private theorem ec99905_8828_1_1318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add ec99905_8828_1_605 ec99905_8828_1_400) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_925 e ec99905_8828_1_605 ec99905_8828_1_400 Bool.false Bool.true (ec99905_8828_1_927 e (ec99905_8828_1_316 e) (ec99905_8828_1_346 e) ec99905_8828_1_457 ec99905_8828_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8828_1_916 e) (ec99905_8828_1_280 e) (ec99905_8828_1_47 e) ec99905_8828_1_278 ec99905_8828_1_293 (ec99905_8828_1_917 e ec99905_8828_1_119 (ec99905_8828_1_280 e) (ec99905_8828_1_694 e) (ec99905_8828_1_1087 e)) (ec99905_8828_1_917 e ec99905_8828_1_152 (ec99905_8828_1_47 e) (ec99905_8828_1_791 e) (ec99905_8828_1_1048 e))) (ec99905_8828_1_918 e ec99905_8828_1_74 (ec99905_8828_1_346 e) (ec99905_8828_1_462 e) (ec99905_8828_1_1141 e)) (ec99905_8828_1_838 e ec_h0)) (ec99905_8828_1_1271 e ec_h0)

private theorem ec99905_8828_1_1319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_340 e) ec99905_8828_1_895 → @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_671 ec99905_8828_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) ec99905_8828_1_671 ec99905_8828_1_895 (ec99905_8828_1_1299 e)

private theorem ec99905_8828_1_1320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_132 e) ec99905_8828_1_574 → @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_588 ec99905_8828_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) ec99905_8828_1_588 ec99905_8828_1_574 (ec99905_8828_1_1308 e)

private theorem ec99905_8828_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_402 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_284 (ec99905_8828_1_402 e) (ec99905_8828_1_1014 e) (ec99905_8828_1_1306 e)

private theorem ec99905_8828_1_1322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_284) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_284 (ec99905_8828_1_402 e) (ec99905_8828_1_1014 e) (ec99905_8828_1_1306 e)

private theorem ec99905_8828_1_1323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_284 (ec99905_8828_1_1014 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_284 (ec99905_8828_1_402 e) (ec99905_8828_1_1014 e) (ec99905_8828_1_1306 e)

private theorem ec99905_8828_1_1324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_591 ec99905_8828_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1224 e (ec99905_8828_1_1229 e)

private theorem ec99905_8828_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_591 ec99905_8828_1_587) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1324 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_514) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_280 e) ec99905_8828_1_514 (nat_lit 65536) (ec99905_8828_1_1315 e)

private theorem ec99905_8828_1_1327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_362 (ec99905_8828_1_1095 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_362 (ec99905_8828_1_280 e) (ec99905_8828_1_1095 e) (ec99905_8828_1_1300 e)

private theorem ec99905_8828_1_1328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_362 (ec99905_8828_1_280 e) (ec99905_8828_1_1095 e) (ec99905_8828_1_1300 e)

private theorem ec99905_8828_1_1329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_362 (ec99905_8828_1_280 e) (ec99905_8828_1_1095 e) (ec99905_8828_1_1300 e)

private theorem ec99905_8828_1_1330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_13 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_199 (ec99905_8828_1_13 e) (ec99905_8828_1_958 e) (ec99905_8828_1_1316 e)

private theorem ec99905_8828_1_1331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_199 (ec99905_8828_1_958 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_199 (ec99905_8828_1_13 e) (ec99905_8828_1_958 e) (ec99905_8828_1_1316 e)

private theorem ec99905_8828_1_1332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_199) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_199 (ec99905_8828_1_13 e) (ec99905_8828_1_958 e) (ec99905_8828_1_1316 e)

private theorem ec99905_8828_1_1333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_361 e) ec99905_8828_1_659 → @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_651 ec99905_8828_1_659) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) ec99905_8828_1_651 ec99905_8828_1_659 (ec99905_8828_1_1310 e)

private theorem ec99905_8828_1_1334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_350 (ec99905_8828_1_109 e) (ec99905_8828_1_1083 e) (ec99905_8828_1_1312 e)

private theorem ec99905_8828_1_1335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_350 (ec99905_8828_1_109 e) (ec99905_8828_1_1083 e) (ec99905_8828_1_1312 e)

private theorem ec99905_8828_1_1336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_350 (ec99905_8828_1_1083 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_350 (ec99905_8828_1_109 e) (ec99905_8828_1_1083 e) (ec99905_8828_1_1312 e)

private theorem ec99905_8828_1_1337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 56623103)) ec99905_8828_1_825) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_825 Bool.false (nat_lit 56623103) (ec99905_8828_1_1325 e)

private theorem ec99905_8828_1_1338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) ec99905_8828_1_713 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_531 ec99905_8828_1_713) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) ec99905_8828_1_531 ec99905_8828_1_713 (ec99905_8828_1_1326 e)

private theorem ec99905_8828_1_1339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_430 e) ec99905_8828_1_770 → @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_580 ec99905_8828_1_770) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) ec99905_8828_1_580 ec99905_8828_1_770 (ec99905_8828_1_1321 e)

private theorem ec99905_8828_1_1340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_235 e) ec99905_8828_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_499 ec99905_8828_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_13 e) (ec99905_8828_1_235 e) ec99905_8828_1_499 ec99905_8828_1_576 (ec99905_8828_1_1330 e)

private theorem ec99905_8828_1_1341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_258 (ec99905_8828_1_1006 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_258 (ec99905_8828_1_99 e) (ec99905_8828_1_1006 e) (ec99905_8828_1_1323 e)

private theorem ec99905_8828_1_1342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_258 (ec99905_8828_1_99 e) (ec99905_8828_1_1006 e) (ec99905_8828_1_1323 e)

private theorem ec99905_8828_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_99 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_258 (ec99905_8828_1_99 e) (ec99905_8828_1_1006 e) (ec99905_8828_1_1323 e)

private theorem ec99905_8828_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_189 (ec99905_8828_1_255 e) (ec99905_8828_1_931 e) (ec99905_8828_1_1331 e)

private theorem ec99905_8828_1_1345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_189 (ec99905_8828_1_255 e) (ec99905_8828_1_931 e) (ec99905_8828_1_1331 e)

private theorem ec99905_8828_1_1346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_189 (ec99905_8828_1_931 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_189 (ec99905_8828_1_255 e) (ec99905_8828_1_931 e) (ec99905_8828_1_1331 e)

private theorem ec99905_8828_1_1347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_804 e) (ec99905_8828_1_785 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_629 ec99905_8828_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1235 e (ec99905_8828_1_1233 e)

private theorem ec99905_8828_1_1348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_47 e) ec99905_8828_1_640 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e)) (Nat.add ec99905_8828_1_665 ec99905_8828_1_640) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_280 e) (ec99905_8828_1_47 e) ec99905_8828_1_665 ec99905_8828_1_640 (ec99905_8828_1_1329 e)

private theorem ec99905_8828_1_1349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_133 e) ec99905_8828_1_653 → @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_668 ec99905_8828_1_653) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) ec99905_8828_1_668 ec99905_8828_1_653 (ec99905_8828_1_1328 e)

private theorem ec99905_8828_1_1350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_629 ec99905_8828_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1347 e (ec99905_8828_1_788 e)

private theorem ec99905_8828_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_673 ec99905_8828_1_677) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1253 e (ec99905_8828_1_1152 e ec99905_8828_1_391 ec99905_8828_1_34 (ec99905_8828_1_1136 e) (ec99905_8828_1_1207 e))

private theorem ec99905_8828_1_1352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 10) ec99905_8828_1_646) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e (ec99905_8828_1_109 e) ec99905_8828_1_646 (nat_lit 10) (ec99905_8828_1_1334 e)

private theorem ec99905_8828_1_1353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_275 e) ec99905_8828_1_669 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_645 ec99905_8828_1_669) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_109 e) (ec99905_8828_1_275 e) ec99905_8828_1_645 ec99905_8828_1_669 (ec99905_8828_1_1335 e)

private theorem ec99905_8828_1_1354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_346 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_359) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_359 (ec99905_8828_1_346 e) (ec99905_8828_1_1091 e) (ec99905_8828_1_1327 e)

private theorem ec99905_8828_1_1355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_359 (ec99905_8828_1_1091 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_359 (ec99905_8828_1_346 e) (ec99905_8828_1_1091 e) (ec99905_8828_1_1327 e)

private theorem ec99905_8828_1_1356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_346 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_359) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_359 (ec99905_8828_1_346 e) (ec99905_8828_1_1091 e) (ec99905_8828_1_1327 e)

private theorem ec99905_8828_1_1357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18) (ec99905_8828_1_255 e))) (Nat.mul (nat_lit 18) ec99905_8828_1_492) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_255 e) ec99905_8828_1_492 (nat_lit 18) (ec99905_8828_1_1344 e)

private theorem ec99905_8828_1_1358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_99 e)) (Nat.mul (nat_lit 3) ec99905_8828_1_566) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1126 e (ec99905_8828_1_99 e) ec99905_8828_1_566 (nat_lit 3) (ec99905_8828_1_1343 e)

private theorem ec99905_8828_1_1359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_832 ec99905_8828_1_951) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_832 ec99905_8828_1_951 Bool.false Bool.false (ec99905_8828_1_1337 e)

private theorem ec99905_8828_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_92 ec99905_8828_1_404 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_491 ec99905_8828_1_404) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_255 e) ec99905_8828_1_92 ec99905_8828_1_491 ec99905_8828_1_404 (ec99905_8828_1_1345 e)

private theorem ec99905_8828_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_66 e) ec99905_8828_1_480 → @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_570 ec99905_8828_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1133 e (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) ec99905_8828_1_570 ec99905_8828_1_480 (ec99905_8828_1_1342 e)

private theorem ec99905_8828_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_165 (ec99905_8828_1_885 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_165 (ec99905_8828_1_229 e) (ec99905_8828_1_885 e) (ec99905_8828_1_1346 e)

private theorem ec99905_8828_1_1363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_165 (ec99905_8828_1_229 e) (ec99905_8828_1_885 e) (ec99905_8828_1_1346 e)

private theorem ec99905_8828_1_1364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_165) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_165 (ec99905_8828_1_229 e) (ec99905_8828_1_885 e) (ec99905_8828_1_1346 e)

private theorem ec99905_8828_1_1365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_240 (ec99905_8828_1_280 e) (ec99905_8828_1_990 e) (ec99905_8828_1_1341 e)

private theorem ec99905_8828_1_1366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_240) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_240 (ec99905_8828_1_280 e) (ec99905_8828_1_990 e) (ec99905_8828_1_1341 e)

private theorem ec99905_8828_1_1367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_240 (ec99905_8828_1_990 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_240 (ec99905_8828_1_280 e) (ec99905_8828_1_990 e) (ec99905_8828_1_1341 e)

private theorem ec99905_8828_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_338 (ec99905_8828_1_1082 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_338 (ec99905_8828_1_47 e) (ec99905_8828_1_1082 e) (ec99905_8828_1_1336 e)

private theorem ec99905_8828_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_338 (ec99905_8828_1_47 e) (ec99905_8828_1_1082 e) (ec99905_8828_1_1336 e)

private theorem ec99905_8828_1_1370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_338 (ec99905_8828_1_47 e) (ec99905_8828_1_1082 e) (ec99905_8828_1_1336 e)

private theorem ec99905_8828_1_1371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_963) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_963 Bool.false (nat_lit 3) (ec99905_8828_1_1350 e)

private theorem ec99905_8828_1_1372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_337 e) ec99905_8828_1_418 → @LT.lt Real Real.instLT (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_506 ec99905_8828_1_418) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) ec99905_8828_1_506 ec99905_8828_1_418 (ec99905_8828_1_1357 e)

private theorem ec99905_8828_1_1373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_698 ec99905_8828_1_705) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1265 e (ec99905_8828_1_1221 e)

private theorem ec99905_8828_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_250 e) ec99905_8828_1_555 → @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_465 ec99905_8828_1_555) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) ec99905_8828_1_465 ec99905_8828_1_555 (ec99905_8828_1_1363 e)

private theorem ec99905_8828_1_1375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_277 e) ec99905_8828_1_632 → @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_654 ec99905_8828_1_632) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_130 e) (ec99905_8828_1_277 e) ec99905_8828_1_654 ec99905_8828_1_632 (ec99905_8828_1_1352 e)

private theorem ec99905_8828_1_1376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_154 (ec99905_8828_1_502 e) (ec99905_8828_1_720 e) (ec99905_8828_1_1362 e)

private theorem ec99905_8828_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_154) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_154 (ec99905_8828_1_502 e) (ec99905_8828_1_720 e) (ec99905_8828_1_1362 e)

private theorem ec99905_8828_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_154 (ec99905_8828_1_720 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_154 (ec99905_8828_1_502 e) (ec99905_8828_1_720 e) (ec99905_8828_1_1362 e)

private theorem ec99905_8828_1_1379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) ec99905_8828_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_558 ec99905_8828_1_637) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_8828_1_1122 e) (ec99905_8828_1_280 e) (ec99905_8828_1_47 e) ec99905_8828_1_558 ec99905_8828_1_637 (ec99905_8828_1_1366 e)

private theorem ec99905_8828_1_1380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_262 ec99905_8828_1_534 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_346 e) ec99905_8828_1_262) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_346 e) ec99905_8828_1_262 ec99905_8828_1_663 ec99905_8828_1_534 (ec99905_8828_1_1354 e)

private theorem ec99905_8828_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_684 ec99905_8828_1_908) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1234 e (ec99905_8828_1_1260 e)

private theorem ec99905_8828_1_1382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_684 ec99905_8828_1_908) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1381 e ec99905_8828_1_159

private theorem ec99905_8828_1_1383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_346 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_214) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_214 (ec99905_8828_1_346 e) (ec99905_8828_1_964 e) (ec99905_8828_1_1367 e)

private theorem ec99905_8828_1_1384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_346 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_214) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_214 (ec99905_8828_1_346 e) (ec99905_8828_1_964 e) (ec99905_8828_1_1367 e)

private theorem ec99905_8828_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_214 (ec99905_8828_1_964 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_214 (ec99905_8828_1_346 e) (ec99905_8828_1_964 e) (ec99905_8828_1_1367 e)

private theorem ec99905_8828_1_1386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_316 e) ec99905_8828_1_880 → @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_661 ec99905_8828_1_880) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) ec99905_8828_1_661 ec99905_8828_1_880 (ec99905_8828_1_1356 e)

private theorem ec99905_8828_1_1387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1005 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_965 ec99905_8828_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_965 ec99905_8828_1_1005 Bool.false Bool.false (ec99905_8828_1_1371 e)

private theorem ec99905_8828_1_1388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_349 (ec99905_8828_1_1084 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_349 (ec99905_8828_1_347 e) (ec99905_8828_1_1084 e) (ec99905_8828_1_1355 e)

private theorem ec99905_8828_1_1389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_347 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_349) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_349 (ec99905_8828_1_347 e) (ec99905_8828_1_1084 e) (ec99905_8828_1_1355 e)

private theorem ec99905_8828_1_1390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_347 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_349) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_349 (ec99905_8828_1_347 e) (ec99905_8828_1_1084 e) (ec99905_8828_1_1355 e)

private theorem ec99905_8828_1_1391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_127 (ec99905_8828_1_664 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_127 (ec99905_8828_1_66 e) (ec99905_8828_1_664 e) (ec99905_8828_1_1378 e)

private theorem ec99905_8828_1_1392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_127 (ec99905_8828_1_66 e) (ec99905_8828_1_664 e) (ec99905_8828_1_1378 e)

private theorem ec99905_8828_1_1393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_127) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_127 (ec99905_8828_1_66 e) (ec99905_8828_1_664 e) (ec99905_8828_1_1378 e)

private theorem ec99905_8828_1_1394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_402 e) ec99905_8828_1_550 → @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_456 ec99905_8828_1_550) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) ec99905_8828_1_456 ec99905_8828_1_550 (ec99905_8828_1_1377 e)

private theorem ec99905_8828_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_319 (ec99905_8828_1_1075 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_319 (ec99905_8828_1_277 e) (ec99905_8828_1_1075 e) (ec99905_8828_1_1368 e)

private theorem ec99905_8828_1_1396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_277 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_319 (ec99905_8828_1_277 e) (ec99905_8828_1_1075 e) (ec99905_8828_1_1368 e)

private theorem ec99905_8828_1_1397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_277 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_319 (ec99905_8828_1_277 e) (ec99905_8828_1_1075 e) (ec99905_8828_1_1368 e)

private theorem ec99905_8828_1_1398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_346 e) ec99905_8828_1_551 (nat_lit 65536) (ec99905_8828_1_1384 e)

private theorem ec99905_8828_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_13 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_202 (ec99905_8828_1_13 e) (ec99905_8828_1_950 e) (ec99905_8828_1_1385 e)

private theorem ec99905_8828_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_202 (ec99905_8828_1_950 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_202 (ec99905_8828_1_13 e) (ec99905_8828_1_950 e) (ec99905_8828_1_1385 e)

private theorem ec99905_8828_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_202 (ec99905_8828_1_13 e) (ec99905_8828_1_950 e) (ec99905_8828_1_1385 e)

private theorem ec99905_8828_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_984) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_984 Bool.false (nat_lit 32767999) (ec99905_8828_1_1382 e)

private theorem ec99905_8828_1_1403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_702 ec99905_8828_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1240 e (ec99905_8828_1_1266 e)

private theorem ec99905_8828_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_702 ec99905_8828_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1403 e ec99905_8828_1_159

private theorem ec99905_8828_1_1405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_620 ec99905_8828_1_615) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1250 e (ec99905_8828_1_1254 e)

private theorem ec99905_8828_1_1406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_620 ec99905_8828_1_615) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1405 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8828_1_66 e)) (Nat.mul (nat_lit 5) ec99905_8828_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1108 e (ec99905_8828_1_66 e) ec99905_8828_1_439 (nat_lit 5) (ec99905_8828_1_1392 e)

private theorem ec99905_8828_1_1408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_8828_1_66 e))) (Nat.mul (nat_lit 32) ec99905_8828_1_431) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_66 e) ec99905_8828_1_431 (nat_lit 32) (ec99905_8828_1_1393 e)

private theorem ec99905_8828_1_1409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_80 (ec99905_8828_1_337 e) (ec99905_8828_1_427 e) (ec99905_8828_1_1391 e)

private theorem ec99905_8828_1_1410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_80 (ec99905_8828_1_427 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_80 (ec99905_8828_1_337 e) (ec99905_8828_1_427 e) (ec99905_8828_1_1391 e)

private theorem ec99905_8828_1_1411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_80 (ec99905_8828_1_337 e) (ec99905_8828_1_427 e) (ec99905_8828_1_1391 e)

private theorem ec99905_8828_1_1412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_361 e) ec99905_8828_1_672 → @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_650 ec99905_8828_1_672) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) ec99905_8828_1_650 ec99905_8828_1_672 (ec99905_8828_1_1390 e)

private theorem ec99905_8828_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) ec99905_8828_1_636 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_631 ec99905_8828_1_636) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1155 e (ec99905_8828_1_277 e) (ec99905_8828_1_47 e) ec99905_8828_1_631 ec99905_8828_1_636 (ec99905_8828_1_1396 e)

private theorem ec99905_8828_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_341 e ec99905_8828_1_92) ec99905_8828_1_716 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e)) (ec99905_8828_1_341 e ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_561 ec99905_8828_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e)) (ec99905_8828_1_341 e ec99905_8828_1_92) ec99905_8828_1_561 ec99905_8828_1_716 (ec99905_8828_1_1398 e)

private theorem ec99905_8828_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_235 e) ec99905_8828_1_602 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_536 ec99905_8828_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1127 e (ec99905_8828_1_13 e) (ec99905_8828_1_235 e) ec99905_8828_1_536 ec99905_8828_1_602 (ec99905_8828_1_1399 e)

private theorem ec99905_8828_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_618 ec99905_8828_1_475) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) ec99905_8828_1_618 ec99905_8828_1_475 (ec99905_8828_1_1103 e ec99905_8828_1_365 (ec99905_8828_1_331 e) (ec99905_8828_1_1092 e) (ec99905_8828_1_1102 e)) (ec99905_8828_1_1364 e)

private theorem ec99905_8828_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_185 (ec99905_8828_1_912 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_185 (ec99905_8828_1_229 e) (ec99905_8828_1_912 e) (ec99905_8828_1_1400 e)

private theorem ec99905_8828_1_1418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_229 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_185 (ec99905_8828_1_229 e) (ec99905_8828_1_912 e) (ec99905_8828_1_1400 e)

private theorem ec99905_8828_1_1419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_229 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_185 (ec99905_8828_1_229 e) (ec99905_8828_1_912 e) (ec99905_8828_1_1400 e)

private theorem ec99905_8828_1_1420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_618 ec99905_8828_1_475) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1416 e (ec99905_8828_1_649 e)

private theorem ec99905_8828_1_1421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_916 e) (Nat.add ec99905_8828_1_676 ec99905_8828_1_757) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_925 e ec99905_8828_1_676 ec99905_8828_1_757 Bool.false Bool.true (ec99905_8828_1_925 e ec99905_8828_1_392 ec99905_8828_1_426 Bool.false Bool.false (ec99905_8828_1_927 e (ec99905_8828_1_133 e) (ec99905_8828_1_280 e) ec99905_8828_1_226 ec99905_8828_1_285 (ec99905_8828_1_924 e (ec99905_8828_1_109 e) ec99905_8828_1_208 (nat_lit 3) (ec99905_8828_1_917 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619440)) (ec99905_8828_1_1197 e))) (ec99905_8828_1_918 e ec99905_8828_1_119 (ec99905_8828_1_280 e) (ec99905_8828_1_694 e) (ec99905_8828_1_1087 e)) (ec99905_8828_1_210 e)) (ec99905_8828_1_923 e ec99905_8828_1_405 Bool.false (nat_lit 2) (ec99905_8828_1_922 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_308 ec99905_8828_1_206 (ec99905_8828_1_917 e ec99905_8828_1_168 (ec99905_8828_1_290 e) (ec99905_8828_1_831 e) (ec99905_8828_1_920 e)) (ec99905_8828_1_918 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619440)) (ec99905_8828_1_1197 e)) (ec99905_8828_1_511 e ec_h0)))) (ec99905_8828_1_1318 e ec_h0)

private theorem ec99905_8828_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_339 (ec99905_8828_1_109 e) (ec99905_8828_1_1081 e) (ec99905_8828_1_1388 e)

private theorem ec99905_8828_1_1423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_339 (ec99905_8828_1_109 e) (ec99905_8828_1_1081 e) (ec99905_8828_1_1388 e)

private theorem ec99905_8828_1_1424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_339 (ec99905_8828_1_1081 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_339 (ec99905_8828_1_109 e) (ec99905_8828_1_1081 e) (ec99905_8828_1_1388 e)

private theorem ec99905_8828_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_58 ec99905_8828_1_216 (ec99905_8828_1_266 e) (ec99905_8828_1_1410 e)

private theorem ec99905_8828_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) ec99905_8828_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_58 ec99905_8828_1_216 (ec99905_8828_1_266 e) (ec99905_8828_1_1410 e)

private theorem ec99905_8828_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_58 (ec99905_8828_1_266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_58 ec99905_8828_1_216 (ec99905_8828_1_266 e) (ec99905_8828_1_1410 e)

private theorem ec99905_8828_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8828_1_337 e))) (Nat.mul (nat_lit 8) ec99905_8828_1_423) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_337 e) ec99905_8828_1_423 (nat_lit 8) (ec99905_8828_1_1411 e)

private theorem ec99905_8828_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3932159)) ec99905_8828_1_845) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_845 Bool.false (nat_lit 3932159) (ec99905_8828_1_1406 e)

private theorem ec99905_8828_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_502 e) ec99905_8828_1_458 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_418 ec99905_8828_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1105 e (ec99905_8828_1_337 e) (ec99905_8828_1_502 e) ec99905_8828_1_418 ec99905_8828_1_458 (ec99905_8828_1_1409 e)

private theorem ec99905_8828_1_1431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_311) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_311 (ec99905_8828_1_352 e) (ec99905_8828_1_1070 e) (ec99905_8828_1_1395 e)

private theorem ec99905_8828_1_1432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_311 (ec99905_8828_1_1070 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_311 (ec99905_8828_1_352 e) (ec99905_8828_1_1070 e) (ec99905_8828_1_1395 e)

private theorem ec99905_8828_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_311) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_311 (ec99905_8828_1_352 e) (ec99905_8828_1_1070 e) (ec99905_8828_1_1395 e)

private theorem ec99905_8828_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_804 e) ec99905_8828_1_597 → @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_453 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) ec99905_8828_1_453 ec99905_8828_1_597 (ec99905_8828_1_1408 e)

private theorem ec99905_8828_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_988) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_988 Bool.false (nat_lit 65535999) (ec99905_8828_1_1404 e)

private theorem ec99905_8828_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_996 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_986 ec99905_8828_1_996) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_986 ec99905_8828_1_996 Bool.false Bool.false (ec99905_8828_1_1402 e)

private theorem ec99905_8828_1_1437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_802) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_802 Bool.false (nat_lit 3) (ec99905_8828_1_1420 e)

private theorem ec99905_8828_1_1438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 ec99905_8828_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e ec99905_8828_1_11 ec99905_8828_1_61 (ec99905_8828_1_175 e) (ec99905_8828_1_1427 e)

private theorem ec99905_8828_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 ec99905_8828_1_11) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e ec99905_8828_1_11 ec99905_8828_1_61 (ec99905_8828_1_175 e) (ec99905_8828_1_1427 e)

private theorem ec99905_8828_1_1440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) ec99905_8828_1_11 (ec99905_8828_1_175 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1101 e ec99905_8828_1_11 ec99905_8828_1_61 (ec99905_8828_1_175 e) (ec99905_8828_1_1427 e)

private theorem ec99905_8828_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_250 e) ec99905_8828_1_590 → @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_515 ec99905_8828_1_590) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) ec99905_8828_1_515 ec99905_8828_1_590 (ec99905_8828_1_1418 e)

private theorem ec99905_8828_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_164 (ec99905_8828_1_502 e) (ec99905_8828_1_774 e) (ec99905_8828_1_1417 e)

private theorem ec99905_8828_1_1443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_164) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_164 (ec99905_8828_1_502 e) (ec99905_8828_1_774 e) (ec99905_8828_1_1417 e)

private theorem ec99905_8828_1_1444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_164 (ec99905_8828_1_774 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_164 (ec99905_8828_1_502 e) (ec99905_8828_1_774 e) (ec99905_8828_1_1417 e)

private theorem ec99905_8828_1_1445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) ec99905_8828_1_106 ec99905_8828_1_407 → @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_406 ec99905_8828_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e ec99905_8828_1_216 ec99905_8828_1_106 ec99905_8828_1_406 ec99905_8828_1_407 (ec99905_8828_1_1425 e)

private theorem ec99905_8828_1_1446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_804 e) ec99905_8828_1_597 → @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_437 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) ec99905_8828_1_437 ec99905_8828_1_597 (ec99905_8828_1_1428 e)

private theorem ec99905_8828_1_1447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_109 e)) (Nat.mul (nat_lit 3) ec99905_8828_1_643) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e (ec99905_8828_1_109 e) ec99905_8828_1_643 (nat_lit 3) (ec99905_8828_1_1422 e)

private theorem ec99905_8828_1_1448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 10) ec99905_8828_1_648) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e (ec99905_8828_1_109 e) ec99905_8828_1_648 (nat_lit 10) (ec99905_8828_1_1423 e)

private theorem ec99905_8828_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_275 e) ec99905_8828_1_681 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_643 ec99905_8828_1_681) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_109 e) (ec99905_8828_1_275 e) ec99905_8828_1_643 ec99905_8828_1_681 (ec99905_8828_1_1422 e)

private theorem ec99905_8828_1_1450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) ec99905_8828_1_557 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_626 ec99905_8828_1_557) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1155 e (ec99905_8828_1_352 e) ec99905_8828_1_35 ec99905_8828_1_626 ec99905_8828_1_557 (ec99905_8828_1_1433 e)

private theorem ec99905_8828_1_1451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_371 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1103 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4178047632588158428539520576)) (ec99905_8828_1_1440 e)

private theorem ec99905_8828_1_1452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_371 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1100 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4178047632588158428539520576)) (ec99905_8828_1_1440 e)

private theorem ec99905_8828_1_1453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1116 e (nat_lit 1048576) (ec99905_8828_1_1438 e)

private theorem ec99905_8828_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_393) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e ec99905_8828_1_61 ec99905_8828_1_393 (nat_lit 18446744073709551616) (ec99905_8828_1_1439 e)

private theorem ec99905_8828_1_1455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_61) (Nat.mul (nat_lit 2) ec99905_8828_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1116 e (nat_lit 2) (ec99905_8828_1_1438 e)

private theorem ec99905_8828_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_298 (ec99905_8828_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_298 (ec99905_8828_1_93 e) (ec99905_8828_1_1068 e) (ec99905_8828_1_1432 e)

private theorem ec99905_8828_1_1457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_93 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_298 (ec99905_8828_1_93 e) (ec99905_8828_1_1068 e) (ec99905_8828_1_1432 e)

private theorem ec99905_8828_1_1458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_298 (ec99905_8828_1_93 e) (ec99905_8828_1_1068 e) (ec99905_8828_1_1432 e)

private theorem ec99905_8828_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_322 (ec99905_8828_1_1078 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_322 (ec99905_8828_1_47 e) (ec99905_8828_1_1078 e) (ec99905_8828_1_1424 e)

private theorem ec99905_8828_1_1460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_322 (ec99905_8828_1_47 e) (ec99905_8828_1_1078 e) (ec99905_8828_1_1424 e)

private theorem ec99905_8828_1_1461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_322 (ec99905_8828_1_47 e) (ec99905_8828_1_1078 e) (ec99905_8828_1_1424 e)

private theorem ec99905_8828_1_1462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_66 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_143 (ec99905_8828_1_66 e) (ec99905_8828_1_723 e) (ec99905_8828_1_1444 e)

private theorem ec99905_8828_1_1463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_66 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_143 (ec99905_8828_1_66 e) (ec99905_8828_1_723 e) (ec99905_8828_1_1444 e)

private theorem ec99905_8828_1_1464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_143 (ec99905_8828_1_723 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_143 (ec99905_8828_1_66 e) (ec99905_8828_1_723 e) (ec99905_8828_1_1444 e)

private theorem ec99905_8828_1_1465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_402 e) ec99905_8828_1_577 → @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_496 ec99905_8828_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) ec99905_8828_1_496 ec99905_8828_1_577 (ec99905_8828_1_1442 e)

private theorem ec99905_8828_1_1466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_999 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_989 ec99905_8828_1_999) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_989 ec99905_8828_1_999 Bool.false Bool.false (ec99905_8828_1_1435 e)

private theorem ec99905_8828_1_1467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (ec99905_8828_1_378 ec99905_8828_1_199) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (Nat.add (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_378 ec99905_8828_1_199) ec99905_8828_1_418)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) ec99905_8828_1_418 (ec99905_8828_1_378 ec99905_8828_1_199) (ec99905_8828_1_1409 e)

private theorem ec99905_8828_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_277 e) ec99905_8828_1_628 → @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_657 ec99905_8828_1_628) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_130 e) (ec99905_8828_1_277 e) ec99905_8828_1_657 ec99905_8828_1_628 (ec99905_8828_1_1448 e)

private theorem ec99905_8828_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add (nat_lit 0) ec99905_8828_1_394) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_1104 e)) (ec99905_8828_1_1438 e)

private theorem ec99905_8828_1_1470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add (nat_lit 0) ec99905_8828_1_394) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1469 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8828_1_1471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 3) ec99905_8828_1_380) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1112 e (ec99905_8828_1_109 e) ec99905_8828_1_380 (nat_lit 3) (ec99905_8828_1_1451 e)

private theorem ec99905_8828_1_1472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_252 e) ec99905_8828_1_595 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_403 ec99905_8828_1_595) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1111 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_403 ec99905_8828_1_595 (ec99905_8828_1_1454 e)

private theorem ec99905_8828_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_8828_1_66 e)) (Nat.mul (nat_lit 5) ec99905_8828_1_480) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1126 e (ec99905_8828_1_66 e) ec99905_8828_1_480 (nat_lit 5) (ec99905_8828_1_1463 e)

private theorem ec99905_8828_1_1474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_8828_1_66 e))) (Nat.mul (nat_lit 32) ec99905_8828_1_493) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_66 e) ec99905_8828_1_493 (nat_lit 32) (ec99905_8828_1_1462 e)

private theorem ec99905_8828_1_1475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_8828_1_93 e))) (Nat.mul (nat_lit 1000) ec99905_8828_1_612) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e (ec99905_8828_1_93 e) ec99905_8828_1_612 (nat_lit 1000) (ec99905_8828_1_1458 e)

private theorem ec99905_8828_1_1476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_129 (ec99905_8828_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_129 (ec99905_8828_1_337 e) (ec99905_8828_1_560 e) (ec99905_8828_1_1464 e)

private theorem ec99905_8828_1_1477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_129 (ec99905_8828_1_337 e) (ec99905_8828_1_560 e) (ec99905_8828_1_1464 e)

private theorem ec99905_8828_1_1478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_129 (ec99905_8828_1_337 e) (ec99905_8828_1_560 e) (ec99905_8828_1_1464 e)

private theorem ec99905_8828_1_1479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_251 ec99905_8828_1_533 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_93 e) ec99905_8828_1_251) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_93 e) ec99905_8828_1_251 ec99905_8828_1_616 ec99905_8828_1_533 (ec99905_8828_1_1457 e)

private theorem ec99905_8828_1_1480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_286 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_282 (ec99905_8828_1_286 e) (ec99905_8828_1_1059 e) (ec99905_8828_1_1456 e)

private theorem ec99905_8828_1_1481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_282 (ec99905_8828_1_1059 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_282 (ec99905_8828_1_286 e) (ec99905_8828_1_1059 e) (ec99905_8828_1_1456 e)

private theorem ec99905_8828_1_1482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_286 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_282 (ec99905_8828_1_286 e) (ec99905_8828_1_1059 e) (ec99905_8828_1_1456 e)

private theorem ec99905_8828_1_1483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 1044511908147039606644146167)) ec99905_8828_1_413) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_413 Bool.true (nat_lit 1044511908147039606644146167) (ec99905_8828_1_1470 e)

private theorem ec99905_8828_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (ec99905_8828_1_280 e) ec99905_8828_1_517 → @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_397 ec99905_8828_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1107 e (ec99905_8828_1_133 e) (ec99905_8828_1_280 e) ec99905_8828_1_397 ec99905_8828_1_517 (ec99905_8828_1_1471 e)

private theorem ec99905_8828_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_277 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_306 (ec99905_8828_1_277 e) (ec99905_8828_1_1072 e) (ec99905_8828_1_1459 e)

private theorem ec99905_8828_1_1486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_277 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_306 (ec99905_8828_1_277 e) (ec99905_8828_1_1072 e) (ec99905_8828_1_1459 e)

private theorem ec99905_8828_1_1487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_306 (ec99905_8828_1_1072 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_306 (ec99905_8828_1_277 e) (ec99905_8828_1_1072 e) (ec99905_8828_1_1459 e)

private theorem ec99905_8828_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_652 ec99905_8828_1_513) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_331 e) (ec99905_8828_1_229 e) ec99905_8828_1_652 ec99905_8828_1_513 (ec99905_8828_1_1123 e ec99905_8828_1_384 (ec99905_8828_1_331 e) (ec99905_8828_1_1098 e) (ec99905_8828_1_1124 e)) (ec99905_8828_1_1419 e)

private theorem ec99905_8828_1_1489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_558 ec99905_8828_1_637) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1379 e (ec99905_8828_1_1123 e ec99905_8828_1_364 (ec99905_8828_1_47 e) (ec99905_8828_1_1085 e) (ec99905_8828_1_1205 e))

private theorem ec99905_8828_1_1490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_652 ec99905_8828_1_513) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1488 e (ec99905_8828_1_649 e)

private theorem ec99905_8828_1_1491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_89 (ec99905_8828_1_366 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_89 ec99905_8828_1_216 (ec99905_8828_1_366 e) (ec99905_8828_1_1476 e)

private theorem ec99905_8828_1_1492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_89 ec99905_8828_1_216 (ec99905_8828_1_366 e) (ec99905_8828_1_1476 e)

private theorem ec99905_8828_1_1493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) ec99905_8828_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_89) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_89 ec99905_8828_1_216 (ec99905_8828_1_366 e) (ec99905_8828_1_1476 e)

private theorem ec99905_8828_1_1494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec99905_8828_1_337 e))) (Nat.mul (nat_lit 8) ec99905_8828_1_464) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_337 e) ec99905_8828_1_464 (nat_lit 8) (ec99905_8828_1_1477 e)

private theorem ec99905_8828_1_1495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_92 ec99905_8828_1_433 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_468 ec99905_8828_1_433) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1137 e ec99905_8828_1_92 ec99905_8828_1_468 ec99905_8828_1_433 (ec99905_8828_1_1478 e)

private theorem ec99905_8828_1_1496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_502 e) ec99905_8828_1_495 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_468 ec99905_8828_1_495) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1137 e (ec99905_8828_1_502 e) ec99905_8828_1_468 ec99905_8828_1_495 (ec99905_8828_1_1478 e)

private theorem ec99905_8828_1_1497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_804 e) ec99905_8828_1_630 → @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_500 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) ec99905_8828_1_500 ec99905_8828_1_630 (ec99905_8828_1_1474 e)

private theorem ec99905_8828_1_1498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_286 e) ec99905_8828_1_598 → @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_627 ec99905_8828_1_598) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_627 ec99905_8828_1_598 (ec99905_8828_1_1475 e)

private theorem ec99905_8828_1_1499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_286 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_604) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e (ec99905_8828_1_286 e) ec99905_8828_1_604 (nat_lit 65536) (ec99905_8828_1_1480 e)

private theorem ec99905_8828_1_1500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_830 Bool.false (nat_lit 3) (ec99905_8828_1_1490 e)

private theorem ec99905_8828_1_1501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_499 ec99905_8828_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1340 e (ec99905_8828_1_1246 e)

private theorem ec99905_8828_1_1502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_346 e) ec99905_8828_1_546 → @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_833 ec99905_8828_1_546) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e (ec99905_8828_1_316 e) (ec99905_8828_1_346 e) ec99905_8828_1_833 ec99905_8828_1_546 (ec99905_8828_1_1489 e)

private theorem ec99905_8828_1_1503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) ec99905_8828_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_42 ec99905_8828_1_110 (ec99905_8828_1_268 e) (ec99905_8828_1_1491 e)

private theorem ec99905_8828_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_42 (ec99905_8828_1_268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_42 ec99905_8828_1_110 (ec99905_8828_1_268 e) (ec99905_8828_1_1491 e)

private theorem ec99905_8828_1_1505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_42 ec99905_8828_1_110 (ec99905_8828_1_268 e) (ec99905_8828_1_1491 e)

private theorem ec99905_8828_1_1506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) ec99905_8828_1_639 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_633 ec99905_8828_1_639) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1184 e (ec99905_8828_1_277 e) (ec99905_8828_1_47 e) ec99905_8828_1_633 ec99905_8828_1_639 (ec99905_8828_1_1485 e)

private theorem ec99905_8828_1_1507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) ec99905_8828_1_106 ec99905_8828_1_440 → @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_455 ec99905_8828_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e ec99905_8828_1_216 ec99905_8828_1_106 ec99905_8828_1_455 ec99905_8828_1_440 (ec99905_8828_1_1492 e)

private theorem ec99905_8828_1_1508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_814 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_249) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_249 (ec99905_8828_1_814 e) (ec99905_8828_1_1036 e) (ec99905_8828_1_1481 e)

private theorem ec99905_8828_1_1509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_249 (ec99905_8828_1_1036 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_249 (ec99905_8828_1_814 e) (ec99905_8828_1_1036 e) (ec99905_8828_1_1481 e)

private theorem ec99905_8828_1_1510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_249) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_249 (ec99905_8828_1_814 e) (ec99905_8828_1_1036 e) (ec99905_8828_1_1481 e)

private theorem ec99905_8828_1_1511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_804 e) ec99905_8828_1_630 → @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_479 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) ec99905_8828_1_479 ec99905_8828_1_630 (ec99905_8828_1_1494 e)

private theorem ec99905_8828_1_1512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_294) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_294 (ec99905_8828_1_352 e) (ec99905_8828_1_1067 e) (ec99905_8828_1_1487 e)

private theorem ec99905_8828_1_1513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_294 (ec99905_8828_1_1067 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_294 (ec99905_8828_1_352 e) (ec99905_8828_1_1067 e) (ec99905_8828_1_1487 e)

private theorem ec99905_8828_1_1514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_294) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_294 (ec99905_8828_1_352 e) (ec99905_8828_1_1067 e) (ec99905_8828_1_1487 e)

private theorem ec99905_8828_1_1515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_453 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1434 e (ec99905_8828_1_1209 e)

private theorem ec99905_8828_1_1516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 ec99905_8828_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e ec99905_8828_1_16 ec99905_8828_1_61 (ec99905_8828_1_176 e) (ec99905_8828_1_1504 e)

private theorem ec99905_8828_1_1517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 ec99905_8828_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e ec99905_8828_1_16 ec99905_8828_1_61 (ec99905_8828_1_176 e) (ec99905_8828_1_1504 e)

private theorem ec99905_8828_1_1518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) ec99905_8828_1_16 (ec99905_8828_1_176 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1125 e ec99905_8828_1_16 ec99905_8828_1_61 (ec99905_8828_1_176 e) (ec99905_8828_1_1504 e)

private theorem ec99905_8828_1_1519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_327 e) ec99905_8828_1_746 → @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_610 ec99905_8828_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) ec99905_8828_1_610 ec99905_8828_1_746 (ec99905_8828_1_1499 e)

private theorem ec99905_8828_1_1520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_47 e) ec99905_8828_1_635 → @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_435 ec99905_8828_1_635) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1133 e ec99905_8828_1_110 (ec99905_8828_1_47 e) ec99905_8828_1_435 ec99905_8828_1_635 (ec99905_8828_1_1505 e)

private theorem ec99905_8828_1_1521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_564 ec99905_8828_1_544) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1282 e (ec99905_8828_1_1309 e)

private theorem ec99905_8828_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_564 ec99905_8828_1_544) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1521 e (ec99905_8828_1_522 e)

private theorem ec99905_8828_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_241 (ec99905_8828_1_1024 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_241 (ec99905_8828_1_329 e) (ec99905_8828_1_1024 e) (ec99905_8828_1_1509 e)

private theorem ec99905_8828_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_241) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_241 (ec99905_8828_1_329 e) (ec99905_8828_1_1024 e) (ec99905_8828_1_1509 e)

private theorem ec99905_8828_1_1525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_241) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_241 (ec99905_8828_1_329 e) (ec99905_8828_1_1024 e) (ec99905_8828_1_1509 e)

private theorem ec99905_8828_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) ec99905_8828_1_562 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_623 ec99905_8828_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1184 e (ec99905_8828_1_352 e) ec99905_8828_1_35 ec99905_8828_1_623 ec99905_8828_1_562 (ec99905_8828_1_1512 e)

private theorem ec99905_8828_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_437 ec99905_8828_1_597) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1446 e (ec99905_8828_1_1209 e)

private theorem ec99905_8828_1_1528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_390 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1123 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001997640128)) (ec99905_8828_1_1518 e)

private theorem ec99905_8828_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_390 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1121 e (nat_lit 1) (ec99905_8828_1_109 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290142196707511001997640128)) (ec99905_8828_1_1518 e)

private theorem ec99905_8828_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_429) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_110 (nat_lit 0) ec99905_8828_1_429 (ec99905_8828_1_1130 e) (ec99905_8828_1_1503 e)

private theorem ec99905_8828_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_429) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1530 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec99905_8828_1_1532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_420) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e ec99905_8828_1_61 ec99905_8828_1_420 (nat_lit 18446744073709551616) (ec99905_8828_1_1516 e)

private theorem ec99905_8828_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_61) (Nat.mul (nat_lit 2) ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1140 e (nat_lit 2) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1140 e (nat_lit 1048576) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18) ec99905_8828_1_61) (Nat.mul (nat_lit 18) ec99905_8828_1_421) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1140 e (nat_lit 18) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_786) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_786 Bool.false (nat_lit 3) (ec99905_8828_1_1522 e)

private theorem ec99905_8828_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_281 (ec99905_8828_1_1062 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_281 (ec99905_8828_1_93 e) (ec99905_8828_1_1062 e) (ec99905_8828_1_1513 e)

private theorem ec99905_8828_1_1538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_93 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_281) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_281 (ec99905_8828_1_93 e) (ec99905_8828_1_1062 e) (ec99905_8828_1_1513 e)

private theorem ec99905_8828_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_281) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_281 (ec99905_8828_1_93 e) (ec99905_8828_1_1062 e) (ec99905_8828_1_1513 e)

private theorem ec99905_8828_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_645 ec99905_8828_1_669) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1353 e (ec99905_8828_1_1262 e)

private theorem ec99905_8828_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_651 ec99905_8828_1_659) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1333 e (ec99905_8828_1_1289 e)

private theorem ec99905_8828_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_347 e) ec99905_8828_1_658 → @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_586 ec99905_8828_1_658) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) ec99905_8828_1_586 ec99905_8828_1_658 (ec99905_8828_1_1524 e)

private theorem ec99905_8828_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_421) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_421 (ec99905_8828_1_1130 e) (ec99905_8828_1_1517 e)

private theorem ec99905_8828_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add (nat_lit 0) ec99905_8828_1_421) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1543 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8828_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 3) ec99905_8828_1_409) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1131 e (ec99905_8828_1_109 e) ec99905_8828_1_409 (nat_lit 3) (ec99905_8828_1_1528 e)

private theorem ec99905_8828_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_454) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_454 Bool.false (nat_lit 1310719) (ec99905_8828_1_1531 e)

private theorem ec99905_8828_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_814 e) ec99905_8828_1_594 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_584 ec99905_8828_1_594) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_329 e) (ec99905_8828_1_814 e) ec99905_8828_1_584 ec99905_8828_1_594 (ec99905_8828_1_1525 e)

private theorem ec99905_8828_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_252 e) ec99905_8828_1_625 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_442 ec99905_8828_1_625) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1132 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_442 ec99905_8828_1_625 (ec99905_8828_1_1532 e)

private theorem ec99905_8828_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_223 (ec99905_8828_1_962 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_223 (ec99905_8828_1_877 e) (ec99905_8828_1_962 e) (ec99905_8828_1_1523 e)

private theorem ec99905_8828_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_877 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_223) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_223 (ec99905_8828_1_877 e) (ec99905_8828_1_962 e) (ec99905_8828_1_1523 e)

private theorem ec99905_8828_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_877 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_223) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_223 (ec99905_8828_1_877 e) (ec99905_8828_1_962 e) (ec99905_8828_1_1523 e)

private theorem ec99905_8828_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_8828_1_93 e))) (Nat.mul (nat_lit 1000) ec99905_8828_1_607) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e (ec99905_8828_1_93 e) ec99905_8828_1_607 (nat_lit 1000) (ec99905_8828_1_1539 e)

private theorem ec99905_8828_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_651 ec99905_8828_1_659) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1541 e (ec99905_8828_1_1080 e)

private theorem ec99905_8828_1_1554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_670 ec99905_8828_1_900) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1281 e (ec99905_8828_1_1351 e)

private theorem ec99905_8828_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 72535549176877750461398959)) ec99905_8828_1_434) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_434 Bool.true (nat_lit 72535549176877750461398959) (ec99905_8828_1_1544 e)

private theorem ec99905_8828_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_670 ec99905_8828_1_900) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1554 e (ec99905_8828_1_789 e ec_h0)

private theorem ec99905_8828_1_1557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_263 (ec99905_8828_1_1054 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_263 (ec99905_8828_1_286 e) (ec99905_8828_1_1054 e) (ec99905_8828_1_1537 e)

private theorem ec99905_8828_1_1558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_286 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_263 (ec99905_8828_1_286 e) (ec99905_8828_1_1054 e) (ec99905_8828_1_1537 e)

private theorem ec99905_8828_1_1559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_286 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_263 (ec99905_8828_1_286 e) (ec99905_8828_1_1054 e) (ec99905_8828_1_1537 e)

private theorem ec99905_8828_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (ec99905_8828_1_280 e) ec99905_8828_1_556 → @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_425 ec99905_8828_1_556) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1129 e (ec99905_8828_1_133 e) (ec99905_8828_1_280 e) ec99905_8828_1_425 ec99905_8828_1_556 (ec99905_8828_1_1545 e)

private theorem ec99905_8828_1_1561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_968 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_478 ec99905_8828_1_968) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_478 ec99905_8828_1_968 Bool.false Bool.false (ec99905_8828_1_1546 e)

private theorem ec99905_8828_1_1562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_207) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_207 ec99905_8828_1_39 (ec99905_8828_1_948 e) (ec99905_8828_1_1549 e)

private theorem ec99905_8828_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_207 (ec99905_8828_1_948 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_207 ec99905_8828_1_39 (ec99905_8828_1_948 e) (ec99905_8828_1_1549 e)

private theorem ec99905_8828_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_207) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_207 ec99905_8828_1_39 (ec99905_8828_1_948 e) (ec99905_8828_1_1549 e)

private theorem ec99905_8828_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_465 ec99905_8828_1_555) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1374 e (ec99905_8828_1_1274 e)

private theorem ec99905_8828_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_465 ec99905_8828_1_555) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1565 e (ec99905_8828_1_140 e)

private theorem ec99905_8828_1_1567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_870 e) ec99905_8828_1_827 → @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_578 ec99905_8828_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) ec99905_8828_1_578 ec99905_8828_1_827 (ec99905_8828_1_1550 e)

private theorem ec99905_8828_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_884) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_884 Bool.false (nat_lit 32767999) (ec99905_8828_1_1553 e)

private theorem ec99905_8828_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_286 e) ec99905_8828_1_601 → @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_621 ec99905_8828_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_621 ec99905_8828_1_601 (ec99905_8828_1_1552 e)

private theorem ec99905_8828_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_581 ec99905_8828_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1251 e (ec99905_8828_1_1407 e)

private theorem ec99905_8828_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_581 ec99905_8828_1_459) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1570 e (ec99905_8828_1_443 e)

private theorem ec99905_8828_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_403 ec99905_8828_1_595) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1472 e (ec99905_8828_1_1100 e ec99905_8828_1_334 (ec99905_8828_1_252 e) (ec99905_8828_1_1053 e) (ec99905_8828_1_1208 e))

private theorem ec99905_8828_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_286 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_603) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e (ec99905_8828_1_286 e) ec99905_8828_1_603 (nat_lit 65536) (ec99905_8828_1_1558 e)

private theorem ec99905_8828_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_976) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_976 Bool.false (nat_lit 32767999) (ec99905_8828_1_1556 e ec_h0)

private theorem ec99905_8828_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_756) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_756 Bool.false (nat_lit 3) (ec99905_8828_1_1566 e)

private theorem ec99905_8828_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_13 e)) (ec99905_8828_1_401 ec99905_8828_1_202) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (Nat.add (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_401 ec99905_8828_1_202) (Nat.mul (nat_lit 18) ec99905_8828_1_421))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) ec99905_8828_1_94 (ec99905_8828_1_13 e) (Nat.mul (nat_lit 18) ec99905_8828_1_421) (ec99905_8828_1_401 ec99905_8828_1_202) (ec99905_8828_1_1535 e)

private theorem ec99905_8828_1_1577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39)) ec99905_8828_1_568 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_8828_1_1153 e) ec99905_8828_1_39 ec99905_8828_1_568 (ec99905_8828_1_1562 e)

private theorem ec99905_8828_1_1578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_237 (ec99905_8828_1_814 e) (ec99905_8828_1_1030 e) (ec99905_8828_1_1557 e)

private theorem ec99905_8828_1_1579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_237 (ec99905_8828_1_1030 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_237 (ec99905_8828_1_814 e) (ec99905_8828_1_1030 e) (ec99905_8828_1_1557 e)

private theorem ec99905_8828_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_814 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_237 (ec99905_8828_1_814 e) (ec99905_8828_1_1030 e) (ec99905_8828_1_1557 e)

private theorem ec99905_8828_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_180 ec99905_8828_1_35 (ec99905_8828_1_932 e) (ec99905_8828_1_1563 e)

private theorem ec99905_8828_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_180 (ec99905_8828_1_932 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_180 ec99905_8828_1_35 (ec99905_8828_1_932 e) (ec99905_8828_1_1563 e)

private theorem ec99905_8828_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_180 ec99905_8828_1_35 (ec99905_8828_1_932 e) (ec99905_8828_1_1563 e)

private theorem ec99905_8828_1_1584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_144 ec99905_8828_1_839 → @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_571 ec99905_8828_1_839) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_39 ec99905_8828_1_144 ec99905_8828_1_571 ec99905_8828_1_839 (ec99905_8828_1_1564 e)

private theorem ec99905_8828_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_761) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_761 Bool.false (nat_lit 3) (ec99905_8828_1_1571 e)

private theorem ec99905_8828_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_683 ec99905_8828_1_903) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1293 e (ec99905_8828_1_1373 e)

private theorem ec99905_8828_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_583 ec99905_8828_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1236 e (ec99905_8828_1_1452 e)

private theorem ec99905_8828_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_583 ec99905_8828_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1587 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_683 ec99905_8828_1_903) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1586 e (ec99905_8828_1_789 e ec_h0)

private theorem ec99905_8828_1_1590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_764 ec99905_8828_1_722) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_764 ec99905_8828_1_722 Bool.false Bool.false (ec99905_8828_1_1575 e)

private theorem ec99905_8828_1_1591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_327 e) ec99905_8828_1_751 → @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_613 ec99905_8828_1_751) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) ec99905_8828_1_613 ec99905_8828_1_751 (ec99905_8828_1_1573 e)

private theorem ec99905_8828_1_1592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_456 ec99905_8828_1_550) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1394 e (ec99905_8828_1_1283 e)

private theorem ec99905_8828_1_1593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_979 ec99905_8828_1_957) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_979 ec99905_8828_1_957 Bool.false Bool.false (ec99905_8828_1_1574 e ec_h0)

private theorem ec99905_8828_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_35 ec99905_8828_1_563 → @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_568 ec99905_8828_1_563) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e ec99905_8828_1_49 ec99905_8828_1_35 ec99905_8828_1_568 ec99905_8828_1_563 (ec99905_8828_1_1577 e)

private theorem ec99905_8828_1_1595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_456 ec99905_8828_1_550) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1592 e (ec99905_8828_1_857 e)

private theorem ec99905_8828_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_768 ec99905_8828_1_740) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_768 ec99905_8828_1_740 Bool.false Bool.false (ec99905_8828_1_1585 e)

private theorem ec99905_8828_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_163 (ec99905_8828_1_252 e) (ec99905_8828_1_882 e) (ec99905_8828_1_1582 e)

private theorem ec99905_8828_1_1598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_163 (ec99905_8828_1_882 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_163 (ec99905_8828_1_252 e) (ec99905_8828_1_882 e) (ec99905_8828_1_1582 e)

private theorem ec99905_8828_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_163 (ec99905_8828_1_252 e) (ec99905_8828_1_882 e) (ec99905_8828_1_1582 e)

private theorem ec99905_8828_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_572 ec99905_8828_1_410) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1267 e (ec99905_8828_1_1426 e)

private theorem ec99905_8828_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_832 ec99905_8828_1_951) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1359 e (ec99905_8828_1_1317 e)

private theorem ec99905_8828_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_500 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1497 e (ec99905_8828_1_1220 e)

private theorem ec99905_8828_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_219 (ec99905_8828_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_219 (ec99905_8828_1_329 e) (ec99905_8828_1_1020 e) (ec99905_8828_1_1579 e)

private theorem ec99905_8828_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_219 (ec99905_8828_1_329 e) (ec99905_8828_1_1020 e) (ec99905_8828_1_1579 e)

private theorem ec99905_8828_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_219 (ec99905_8828_1_329 e) (ec99905_8828_1_1020 e) (ec99905_8828_1_1579 e)

private theorem ec99905_8828_1_1606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 56623103)) ec99905_8828_1_735) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1106 e ec99905_8828_1_735 Bool.false (nat_lit 56623103) (ec99905_8828_1_1588 e ec_h0)

private theorem ec99905_8828_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_13 e) (ec99905_8828_1_235 e)) (Nat.add ec99905_8828_1_536 ec99905_8828_1_602) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1415 e (ec99905_8828_1_1277 e)

private theorem ec99905_8828_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_435 ec99905_8828_1_635) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1520 e (ec99905_8828_1_1121 e ec99905_8828_1_364 (ec99905_8828_1_47 e) (ec99905_8828_1_1085 e) (ec99905_8828_1_1205 e))

private theorem ec99905_8828_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_435 ec99905_8828_1_635) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1608 e (ec99905_8828_1_195 e ec_h0)

private theorem ec99905_8828_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_250 e) (ec99905_8828_1_132 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_588 ec99905_8828_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1320 e (ec99905_8828_1_1358 e)

private theorem ec99905_8828_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_588 ec99905_8828_1_574) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1610 e (ec99905_8828_1_522 e)

private theorem ec99905_8828_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_982 Bool.false (nat_lit 65535999) (ec99905_8828_1_1589 e ec_h0)

private theorem ec99905_8828_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_675 ec99905_8828_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1252 e (ec99905_8828_1_1457 e)

private theorem ec99905_8828_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_675 ec99905_8828_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1613 e (ec99905_8828_1_686 e ec_h0)

private theorem ec99905_8828_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_738) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_738 Bool.false (nat_lit 3) (ec99905_8828_1_1595 e)

private theorem ec99905_8828_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_92 ec99905_8828_1_471 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_548 ec99905_8828_1_471) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_252 e) ec99905_8828_1_92 ec99905_8828_1_548 ec99905_8828_1_471 (ec99905_8828_1_1597 e)

private theorem ec99905_8828_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_139 (ec99905_8828_1_290 e) (ec99905_8828_1_810 e) (ec99905_8828_1_1598 e)

private theorem ec99905_8828_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_139 (ec99905_8828_1_290 e) (ec99905_8828_1_810 e) (ec99905_8828_1_1598 e)

private theorem ec99905_8828_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_139 (ec99905_8828_1_810 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_139 (ec99905_8828_1_290 e) (ec99905_8828_1_810 e) (ec99905_8828_1_1598 e)

private theorem ec99905_8828_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_290 e) ec99905_8828_1_528 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_545 ec99905_8828_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_545 ec99905_8828_1_528 (ec99905_8828_1_1599 e)

private theorem ec99905_8828_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_479 ec99905_8828_1_630) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1511 e (ec99905_8828_1_1220 e)

private theorem ec99905_8828_1_1622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_801) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_801 Bool.false (nat_lit 1310719) (ec99905_8828_1_1609 e ec_h0)

private theorem ec99905_8828_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_820) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_820 Bool.false (nat_lit 3) (ec99905_8828_1_1611 e)

private theorem ec99905_8828_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_347 e) ec99905_8828_1_656 → @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_585 ec99905_8828_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) ec99905_8828_1_585 ec99905_8828_1_656 (ec99905_8828_1_1605 e)

private theorem ec99905_8828_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_814 e) ec99905_8828_1_593 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_589 ec99905_8828_1_593) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_329 e) (ec99905_8828_1_814 e) ec99905_8828_1_589 ec99905_8828_1_593 (ec99905_8828_1_1604 e)

private theorem ec99905_8828_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_537 ec99905_8828_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1313 e (ec99905_8828_1_1392 e)

private theorem ec99905_8828_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_877 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_204 (ec99905_8828_1_877 e) (ec99905_8828_1_945 e) (ec99905_8828_1_1603 e)

private theorem ec99905_8828_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_877 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_204 (ec99905_8828_1_877 e) (ec99905_8828_1_945 e) (ec99905_8828_1_1603 e)

private theorem ec99905_8828_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_204 (ec99905_8828_1_945 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_204 (ec99905_8828_1_877 e) (ec99905_8828_1_945 e) (ec99905_8828_1_1603 e)

private theorem ec99905_8828_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_537 ec99905_8828_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1626 e (ec99905_8828_1_179 e ec_h0)

private theorem ec99905_8828_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_643 ec99905_8828_1_681) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1449 e (ec99905_8828_1_1279 e)

private theorem ec99905_8828_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_947 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_747 ec99905_8828_1_947) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_747 ec99905_8828_1_947 Bool.false Bool.false (ec99905_8828_1_1615 e)

private theorem ec99905_8828_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_871) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_871 Bool.false (nat_lit 32767999) (ec99905_8828_1_1614 e ec_h0)

private theorem ec99905_8828_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_650 ec99905_8828_1_672) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1412 e (ec99905_8828_1_1298 e)

private theorem ec99905_8828_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_123 ec99905_8828_1_238 (ec99905_8828_1_719 e) (ec99905_8828_1_1619 e)

private theorem ec99905_8828_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_123 (ec99905_8828_1_719 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_123 ec99905_8828_1_238 (ec99905_8828_1_719 e) (ec99905_8828_1_1619 e)

private theorem ec99905_8828_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_238) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_123 ec99905_8828_1_238 (ec99905_8828_1_719 e) (ec99905_8828_1_1619 e)

private theorem ec99905_8828_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_109 e) ec99905_8828_1_645 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_529 ec99905_8828_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_529 ec99905_8828_1_645 (ec99905_8828_1_1617 e)

private theorem ec99905_8828_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1040 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_985 ec99905_8828_1_1040) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_985 ec99905_8828_1_1040 Bool.false Bool.false (ec99905_8828_1_1612 e ec_h0)

private theorem ec99905_8828_1_1640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 11)) ec99905_8828_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1106 e ec99905_8828_1_732 Bool.false (nat_lit 11) (ec99905_8828_1_1630 e ec_h0)

private theorem ec99905_8828_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_650 ec99905_8828_1_672) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1634 e (ec99905_8828_1_1080 e)

private theorem ec99905_8828_1_1642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1015 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_807 ec99905_8828_1_1015) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_807 ec99905_8828_1_1015 Bool.false Bool.true (ec99905_8828_1_1622 e ec_h0)

private theorem ec99905_8828_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_188 ec99905_8828_1_39 (ec99905_8828_1_930 e) (ec99905_8828_1_1629 e)

private theorem ec99905_8828_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_188 ec99905_8828_1_39 (ec99905_8828_1_930 e) (ec99905_8828_1_1629 e)

private theorem ec99905_8828_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_188 (ec99905_8828_1_930 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_188 ec99905_8828_1_39 (ec99905_8828_1_930 e) (ec99905_8828_1_1629 e)

private theorem ec99905_8828_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_870 e) ec99905_8828_1_824 → @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_579 ec99905_8828_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) ec99905_8828_1_579 ec99905_8828_1_824 (ec99905_8828_1_1628 e)

private theorem ec99905_8828_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_743 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_878 ec99905_8828_1_743) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_878 ec99905_8828_1_743 Bool.false Bool.true (ec99905_8828_1_1633 e ec_h0)

private theorem ec99905_8828_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_8828_1_238) (Nat.mul (nat_lit 5) ec99905_8828_1_518) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1172 e (nat_lit 5) (ec99905_8828_1_1635 e)

private theorem ec99905_8828_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8828_1_238) (Nat.mul (nat_lit 595) ec99905_8828_1_518) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1172 e (nat_lit 595) (ec99905_8828_1_1635 e)

private theorem ec99905_8828_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8828_1_238)) (Nat.mul (nat_lit 100) ec99905_8828_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e ec99905_8828_1_238 ec99905_8828_1_520 (nat_lit 100) (ec99905_8828_1_1637 e)

private theorem ec99905_8828_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_76 ec99905_8828_1_351 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_76 (ec99905_8828_1_539 e) ec99905_8828_1_351 (ec99905_8828_1_1636 e)

private theorem ec99905_8828_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_539 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_76 (ec99905_8828_1_539 e) ec99905_8828_1_351 (ec99905_8828_1_1636 e)

private theorem ec99905_8828_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_539 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_76 (ec99905_8828_1_539 e) ec99905_8828_1_351 (ec99905_8828_1_1636 e)

private theorem ec99905_8828_1_1654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_428 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_736 ec99905_8828_1_428) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_736 ec99905_8828_1_428 Bool.false Bool.true (ec99905_8828_1_1640 e ec_h0)

private theorem ec99905_8828_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_894) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_894 Bool.false (nat_lit 65535999) (ec99905_8828_1_1641 e)

private theorem ec99905_8828_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_229 e) (ec99905_8828_1_250 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_515 ec99905_8828_1_590) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1441 e (ec99905_8828_1_1307 e)

private theorem ec99905_8828_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_515 ec99905_8828_1_590) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1656 e (ec99905_8828_1_140 e)

private theorem ec99905_8828_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39)) ec99905_8828_1_573 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_8828_1_1174 e) ec99905_8828_1_39 ec99905_8828_1_573 (ec99905_8828_1_1644 e)

private theorem ec99905_8828_1_1659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_162 ec99905_8828_1_35 (ec99905_8828_1_902 e) (ec99905_8828_1_1645 e)

private theorem ec99905_8828_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_162 ec99905_8828_1_35 (ec99905_8828_1_902 e) (ec99905_8828_1_1645 e)

private theorem ec99905_8828_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_162 (ec99905_8828_1_902 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_162 ec99905_8828_1_35 (ec99905_8828_1_902 e) (ec99905_8828_1_1645 e)

private theorem ec99905_8828_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_144 ec99905_8828_1_852 → @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_567 ec99905_8828_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_39 ec99905_8828_1_144 ec99905_8828_1_567 ec99905_8828_1_852 (ec99905_8828_1_1643 e)

private theorem ec99905_8828_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_235 e) (ec99905_8828_1_91 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_600 ec99905_8828_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1286 e (ec99905_8828_1_1473 e)

private theorem ec99905_8828_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_600 ec99905_8828_1_505) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1663 e (ec99905_8828_1_443 e)

private theorem ec99905_8828_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_60 ec99905_8828_1_230 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230 (ec99905_8828_1_1651 e)

private theorem ec99905_8828_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230 (ec99905_8828_1_1651 e)

private theorem ec99905_8828_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230 (ec99905_8828_1_1651 e)

private theorem ec99905_8828_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_103 ec99905_8828_1_470 → @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_525 ec99905_8828_1_470) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_525 ec99905_8828_1_470 (ec99905_8828_1_1650 e)

private theorem ec99905_8828_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_569 ec99905_8828_1_779) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1270 e (ec99905_8828_1_1501 e)

private theorem ec99905_8828_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_569 ec99905_8828_1_779) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1669 e (ec99905_8828_1_279 e)

private theorem ec99905_8828_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_877 e) ec99905_8828_1_582 → @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_498 ec99905_8828_1_582) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) ec99905_8828_1_498 ec99905_8828_1_582 (ec99905_8828_1_1652 e)

private theorem ec99905_8828_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_794) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_794 Bool.false (nat_lit 3) (ec99905_8828_1_1657 e)

private theorem ec99905_8828_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_442 ec99905_8828_1_625) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1548 e (ec99905_8828_1_1238 e)

private theorem ec99905_8828_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_798) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_798 Bool.false (nat_lit 3) (ec99905_8828_1_1664 e)

private theorem ec99905_8828_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_35 ec99905_8828_1_559 → @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_573 ec99905_8828_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e ec99905_8828_1_49 ec99905_8828_1_35 ec99905_8828_1_573 ec99905_8828_1_559 (ec99905_8828_1_1658 e)

private theorem ec99905_8828_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_145 (ec99905_8828_1_840 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_145 (ec99905_8828_1_252 e) (ec99905_8828_1_840 e) (ec99905_8828_1_1661 e)

private theorem ec99905_8828_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_145 (ec99905_8828_1_252 e) (ec99905_8828_1_840 e) (ec99905_8828_1_1661 e)

private theorem ec99905_8828_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_145 (ec99905_8828_1_252 e) (ec99905_8828_1_840 e) (ec99905_8828_1_1661 e)

private theorem ec99905_8828_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_20 ec99905_8828_1_147 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147 (ec99905_8828_1_1665 e)

private theorem ec99905_8828_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147 (ec99905_8828_1_1665 e)

private theorem ec99905_8828_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147 (ec99905_8828_1_1665 e)

private theorem ec99905_8828_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_47 e) ec99905_8828_1_638 → @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_481 ec99905_8828_1_638) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e ec99905_8828_1_110 (ec99905_8828_1_47 e) ec99905_8828_1_481 ec99905_8828_1_638 (ec99905_8828_1_1666 e)

private theorem ec99905_8828_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_906) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_906 Bool.false (nat_lit 3) (ec99905_8828_1_1670 e)

private theorem ec99905_8828_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_654 ec99905_8828_1_632) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1375 e (ec99905_8828_1_1397 e)

private theorem ec99905_8828_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_654 ec99905_8828_1_632) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1684 e (ec99905_8828_1_211 e)

private theorem ec99905_8828_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_803 ec99905_8828_1_739) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_803 ec99905_8828_1_739 Bool.false Bool.false (ec99905_8828_1_1672 e)

private theorem ec99905_8828_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_403 ec99905_8828_1_595) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1572 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_502 e) (ec99905_8828_1_402 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_496 ec99905_8828_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1465 e (ec99905_8828_1_1322 e)

private theorem ec99905_8828_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_496 ec99905_8828_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1688 e (ec99905_8828_1_857 e)

private theorem ec99905_8828_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_773 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_811 ec99905_8828_1_773) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_811 ec99905_8828_1_773 Bool.false Bool.false (ec99905_8828_1_1674 e)

private theorem ec99905_8828_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_506 ec99905_8828_1_418) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1372 e (ec99905_8828_1_1409 e)

private theorem ec99905_8828_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_631 ec99905_8828_1_636) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1413 e (ec99905_8828_1_1370 e)

private theorem ec99905_8828_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_696 ec99905_8828_1_609) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1264 e (ec99905_8828_1_1538 e)

private theorem ec99905_8828_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_325 e) ec99905_8828_1_216) (Nat.add ec99905_8828_1_592 ec99905_8828_1_448) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1303 e (ec99905_8828_1_1493 e)

private theorem ec99905_8828_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (Nat.add (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_378 ec99905_8828_1_199) ec99905_8828_1_418)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1467 e (ec99905_8828_1_1332 e)

private theorem ec99905_8828_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (Nat.add (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Nat.mul (Nat.succ (nat_lit 3)) (Nat.add (ec99905_8828_1_378 ec99905_8828_1_199) ec99905_8828_1_418)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1695 e (nat_lit 3)

private theorem ec99905_8828_1_1697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_696 ec99905_8828_1_609) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1693 e (ec99905_8828_1_686 e ec_h0)

private theorem ec99905_8828_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) s → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1696 e ((by decide +kernel))

private theorem ec99905_8828_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4178047632588158428539520576) ec99905_8828_1_371 (ec99905_8828_1_1096 e)) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) Bool.true → @LE.le Real Real.instLE (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1698 e Bool.true

private theorem ec99905_8828_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_614 ec99905_8828_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1269 e (ec99905_8828_1_1529 e)

private theorem ec99905_8828_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348858913607680)) (ec99905_8828_1_1679 e)

private theorem ec99905_8828_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348858913607680)) (ec99905_8828_1_1679 e)

private theorem ec99905_8828_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_614 ec99905_8828_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1700 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_110 (nat_lit 0) ec99905_8828_1_488 (ec99905_8828_1_1162 e) (ec99905_8828_1_1667 e)

private theorem ec99905_8828_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1704 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec99905_8828_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_38) (Nat.mul (nat_lit 2) ec99905_8828_1_467) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_38 ec99905_8828_1_467 (nat_lit 2) (ec99905_8828_1_1681 e)

private theorem ec99905_8828_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8828_1_38)) (Nat.mul (nat_lit 256) ec99905_8828_1_466) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e ec99905_8828_1_38 ec99905_8828_1_466 (nat_lit 256) (ec99905_8828_1_1680 e)

private theorem ec99905_8828_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_92 ec99905_8828_1_484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_543 ec99905_8828_1_484) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_252 e) ec99905_8828_1_92 ec99905_8828_1_543 ec99905_8828_1_484 (ec99905_8828_1_1678 e)

private theorem ec99905_8828_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_125 (ec99905_8828_1_290 e) (ec99905_8828_1_742 e) (ec99905_8828_1_1676 e)

private theorem ec99905_8828_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_125 (ec99905_8828_1_742 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_125 (ec99905_8828_1_290 e) (ec99905_8828_1_742 e) (ec99905_8828_1_1676 e)

private theorem ec99905_8828_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_125 (ec99905_8828_1_290 e) (ec99905_8828_1_742 e) (ec99905_8828_1_1676 e)

private theorem ec99905_8828_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_290 e) ec99905_8828_1_526 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_542 ec99905_8828_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_542 ec99905_8828_1_526 (ec99905_8828_1_1677 e)

private theorem ec99905_8828_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_953 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_911 ec99905_8828_1_953) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_911 ec99905_8828_1_953 Bool.false Bool.false (ec99905_8828_1_1683 e)

private theorem ec99905_8828_1_1714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_668 ec99905_8828_1_653) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1349 e (ec99905_8828_1_1447 e)

private theorem ec99905_8828_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_668 ec99905_8828_1_653) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1714 e (ec99905_8828_1_210 e)

private theorem ec99905_8828_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_397 ec99905_8828_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1484 e (ec99905_8828_1_1314 e)

private theorem ec99905_8828_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_397 ec99905_8828_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1716 e (ec99905_8828_1_210 e)

private theorem ec99905_8828_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 56623103)) ec99905_8828_1_752) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1106 e ec99905_8828_1_752 Bool.true (nat_lit 56623103) (ec99905_8828_1_1687 e ec_h0)

private theorem ec99905_8828_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_868) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_868 Bool.false (nat_lit 32767999) (ec99905_8828_1_1685 e)

private theorem ec99905_8828_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_777) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_777 Bool.false (nat_lit 3) (ec99905_8828_1_1689 e)

private theorem ec99905_8828_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e)) (Nat.add ec99905_8828_1_665 ec99905_8828_1_640) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1348 e (ec99905_8828_1_1461 e)

private theorem ec99905_8828_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_418 ec99905_8828_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1430 e (ec99905_8828_1_1376 e)

private theorem ec99905_8828_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3932159)) ec99905_8828_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_766 Bool.false (nat_lit 3932159) (ec99905_8828_1_1703 e ec_h0)

private theorem ec99905_8828_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_452) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1168 e (nat_lit 1048576) (ec99905_8828_1_1702 e)

private theorem ec99905_8828_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_449) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e ec99905_8828_1_61 ec99905_8828_1_449 (nat_lit 18446744073709551616) (ec99905_8828_1_1701 e)

private theorem ec99905_8828_1_1726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8828_1_61) (Nat.mul (nat_lit 70) ec99905_8828_1_452) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1168 e (nat_lit 70) (ec99905_8828_1_1702 e)

private theorem ec99905_8828_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_352 e) ec99905_8828_1_622 → @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_864 ec99905_8828_1_622) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_318 e) (ec99905_8828_1_352 e) ec99905_8828_1_864 ec99905_8828_1_622 (ec99905_8828_1_1692 e)

private theorem ec99905_8828_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_509) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_509 Bool.false (nat_lit 32767999) (ec99905_8828_1_1705 e)

private theorem ec99905_8828_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 18874367)) ec99905_8828_1_717) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_717 Bool.false (nat_lit 18874367) (ec99905_8828_1_1717 e)

private theorem ec99905_8828_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_261 ec99905_8828_1_538 → @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_489 ec99905_8828_1_538) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e ec99905_8828_1_62 ec99905_8828_1_261 ec99905_8828_1_489 ec99905_8828_1_538 (ec99905_8828_1_1707 e)

private theorem ec99905_8828_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_881 Bool.false (nat_lit 65535999) (ec99905_8828_1_1697 e ec_h0)

private theorem ec99905_8828_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_82 ec99905_8828_1_238 (ec99905_8828_1_662 e) (ec99905_8828_1_1710 e)

private theorem ec99905_8828_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_238) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_82 ec99905_8828_1_238 (ec99905_8828_1_662 e) (ec99905_8828_1_1710 e)

private theorem ec99905_8828_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_82 (ec99905_8828_1_662 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_82 ec99905_8828_1_238 (ec99905_8828_1_662 e) (ec99905_8828_1_1710 e)

private theorem ec99905_8828_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_109 e) ec99905_8828_1_643 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_535 ec99905_8828_1_643) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1181 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_535 ec99905_8828_1_643 (ec99905_8828_1_1711 e)

private theorem ec99905_8828_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_491 ec99905_8828_1_404) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1360 e (ec99905_8828_1_1453 e)

private theorem ec99905_8828_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_888) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_888 Bool.false (nat_lit 65535999) (ec99905_8828_1_1715 e)

private theorem ec99905_8828_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_570 ec99905_8828_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1361 e (ec99905_8828_1_1463 e)

private theorem ec99905_8828_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_570 ec99905_8828_1_480) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1738 e (ec99905_8828_1_179 e ec_h0)

private theorem ec99905_8828_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_890 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_875 ec99905_8828_1_890) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_875 ec99905_8828_1_890 Bool.false Bool.false (ec99905_8828_1_1719 e)

private theorem ec99905_8828_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_960 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_793 ec99905_8828_1_960) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_793 ec99905_8828_1_960 Bool.false Bool.false (ec99905_8828_1_1720 e)

private theorem ec99905_8828_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_37 ec99905_8828_1_238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_697 ec99905_8828_1_518) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_37 ec99905_8828_1_238 ec99905_8828_1_697 ec99905_8828_1_518 (ec99905_8828_1_1150 e ec99905_8828_1_411 ec99905_8828_1_37 (ec99905_8828_1_1139 e) (ec99905_8828_1_1202 e)) (ec99905_8828_1_1635 e)

private theorem ec99905_8828_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_697 ec99905_8828_1_518) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1742 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_8828_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_452 (ec99905_8828_1_1162 e) (ec99905_8828_1_1702 e)

private theorem ec99905_8828_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1744 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8828_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_252 e) ec99905_8828_1_548 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_469 ec99905_8828_1_548) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_469 ec99905_8828_1_548 (ec99905_8828_1_1725 e)

private theorem ec99905_8828_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8828_1_238) (Nat.mul (nat_lit 595) ec99905_8828_1_519) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1191 e (nat_lit 595) (ec99905_8828_1_1732 e)

private theorem ec99905_8828_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8828_1_238)) (Nat.mul (nat_lit 100) ec99905_8828_1_521) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e ec99905_8828_1_238 ec99905_8828_1_521 (nat_lit 100) (ec99905_8828_1_1733 e)

private theorem ec99905_8828_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8828_1_238) (Nat.mul (nat_lit 3) ec99905_8828_1_519) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1191 e (nat_lit 3) (ec99905_8828_1_1732 e)

private theorem ec99905_8828_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_43 ec99905_8828_1_231 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_43 (ec99905_8828_1_539 e) ec99905_8828_1_231 (ec99905_8828_1_1734 e)

private theorem ec99905_8828_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_539 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_43 (ec99905_8828_1_539 e) ec99905_8828_1_231 (ec99905_8828_1_1734 e)

private theorem ec99905_8828_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_539 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_43 (ec99905_8828_1_539 e) ec99905_8828_1_231 (ec99905_8828_1_1734 e)

private theorem ec99905_8828_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 11)) ec99905_8828_1_767) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_767 Bool.false (nat_lit 11) (ec99905_8828_1_1739 e ec_h0)

private theorem ec99905_8828_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_975 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_886 ec99905_8828_1_975) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_886 ec99905_8828_1_975 Bool.false Bool.false (ec99905_8828_1_1731 e ec_h0)

private theorem ec99905_8828_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_899 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_897 ec99905_8828_1_899) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_897 ec99905_8828_1_899 Bool.false Bool.false (ec99905_8828_1_1737 e)

private theorem ec99905_8828_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 131071999)) ec99905_8828_1_844) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_844 Bool.false (nat_lit 131071999) (ec99905_8828_1_1743 e)

private theorem ec99905_8828_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 5440166169819087212100817407)) ec99905_8828_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_473 Bool.true (nat_lit 5440166169819087212100817407) (ec99905_8828_1_1745 e)

private theorem ec99905_8828_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_660 ec99905_8828_1_883) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1304 e (ec99905_8828_1_1540 e)

private theorem ec99905_8828_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156 (ec99905_8828_1_1750 e)

private theorem ec99905_8828_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_15 ec99905_8828_1_156 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156 (ec99905_8828_1_1750 e)

private theorem ec99905_8828_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156 (ec99905_8828_1_1750 e)

private theorem ec99905_8828_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_775 ec99905_8828_1_463) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_775 ec99905_8828_1_463 Bool.false Bool.true (ec99905_8828_1_1753 e ec_h0)

private theorem ec99905_8828_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_103 ec99905_8828_1_490 → @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_530 ec99905_8828_1_490) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_530 ec99905_8828_1_490 (ec99905_8828_1_1748 e)

private theorem ec99905_8828_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_877 e) ec99905_8828_1_575 → @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_503 ec99905_8828_1_575) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) ec99905_8828_1_503 ec99905_8828_1_575 (ec99905_8828_1_1751 e)

private theorem ec99905_8828_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_586 ec99905_8828_1_658) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1542 e (ec99905_8828_1_1311 e)

private theorem ec99905_8828_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_586 ec99905_8828_1_658) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1765 e (ec99905_8828_1_642 e)

private theorem ec99905_8828_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_31 ec99905_8828_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_704 ec99905_8828_1_483) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_31 ec99905_8828_1_65 ec99905_8828_1_704 ec99905_8828_1_483 (ec99905_8828_1_1150 e ec99905_8828_1_419 ec99905_8828_1_31 (ec99905_8828_1_1144 e) (ec99905_8828_1_1154 e)) (ec99905_8828_1_1706 e)

private theorem ec99905_8828_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_704 ec99905_8828_1_483) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1767 e ec99905_8828_1_102

private theorem ec99905_8828_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_494 ec99905_8828_1_523) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_494 ec99905_8828_1_523 Bool.true Bool.false (ec99905_8828_1_1757 e)

private theorem ec99905_8828_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_848 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_854 ec99905_8828_1_848) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_854 ec99905_8828_1_848 Bool.false Bool.false (ec99905_8828_1_1756 e)

private theorem ec99905_8828_1_1771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_660 ec99905_8828_1_883) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1758 e (ec99905_8828_1_1171 e ec_h0)

private theorem ec99905_8828_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123914093895680)) (ec99905_8828_1_1760 e)

private theorem ec99905_8828_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123914093895680)) (ec99905_8828_1_1760 e)

private theorem ec99905_8828_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_38) (Nat.mul (nat_lit 2) ec99905_8828_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_38 ec99905_8828_1_482 (nat_lit 2) (ec99905_8828_1_1761 e)

private theorem ec99905_8828_1_1775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8828_1_38)) (Nat.mul (nat_lit 256) ec99905_8828_1_485) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e ec99905_8828_1_38 ec99905_8828_1_485 (nat_lit 256) (ec99905_8828_1_1759 e)

private theorem ec99905_8828_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_851) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_851 Bool.false (nat_lit 32767999) (ec99905_8828_1_1766 e)

private theorem ec99905_8828_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_842) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_842 Bool.false (nat_lit 32767999) (ec99905_8828_1_1768 e)

private theorem ec99905_8828_1_1778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_833 ec99905_8828_1_546) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1502 e (ec99905_8828_1_1383 e)

private theorem ec99905_8828_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_969 Bool.false (nat_lit 32767999) (ec99905_8828_1_1771 e ec_h0)

private theorem ec99905_8828_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_833 ec99905_8828_1_546) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1778 e (ec99905_8828_1_838 e ec_h0)

private theorem ec99905_8828_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_611 ec99905_8828_1_708) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1110 e (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) ec99905_8828_1_611 ec99905_8828_1_708 (ec99905_8828_1_1103 e ec99905_8828_1_357 (ec99905_8828_1_695 e) (ec99905_8828_1_1079 e) (ec99905_8828_1_1200 e)) (ec99905_8828_1_1722 e)

private theorem ec99905_8828_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8828_1_61) (Nat.mul (nat_lit 70) ec99905_8828_1_474) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1190 e (nat_lit 70) (ec99905_8828_1_1773 e)

private theorem ec99905_8828_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_474) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1190 e (nat_lit 1048576) (ec99905_8828_1_1773 e)

private theorem ec99905_8828_1_1784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_472) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e ec99905_8828_1_61 ec99905_8828_1_472 (nat_lit 18446744073709551616) (ec99905_8828_1_1772 e)

private theorem ec99905_8828_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_406 ec99905_8828_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1445 e (ec99905_8828_1_1455 e)

private theorem ec99905_8828_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_611 ec99905_8828_1_708) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1781 e (ec99905_8828_1_667 e)

private theorem ec99905_8828_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_406 ec99905_8828_1_407) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1785 e ec99905_8828_1_326

private theorem ec99905_8828_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_261 ec99905_8828_1_527 → @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_504 ec99905_8828_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1181 e ec99905_8828_1_62 ec99905_8828_1_261 ec99905_8828_1_504 ec99905_8828_1_527 (ec99905_8828_1_1775 e)

private theorem ec99905_8828_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_700 ec99905_8828_1_467) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1216 e (ec99905_8828_1_1681 e)

private theorem ec99905_8828_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_442 ec99905_8828_1_625) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1673 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1004 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_859 ec99905_8828_1_1004) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_859 ec99905_8828_1_1004 Bool.false Bool.false (ec99905_8828_1_1776 e)

private theorem ec99905_8828_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_674) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_674 Bool.false (nat_lit 3) (ec99905_8828_1_1787 e)

private theorem ec99905_8828_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_934) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_934 Bool.false (nat_lit 1310719) (ec99905_8828_1_1780 e ec_h0)

private theorem ec99905_8828_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_889) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_889 Bool.false (nat_lit 3) (ec99905_8828_1_1786 e)

private theorem ec99905_8828_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add (nat_lit 0) ec99905_8828_1_474) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_474 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_1174 e)) (ec99905_8828_1_1773 e)

private theorem ec99905_8828_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add (nat_lit 0) ec99905_8828_1_474) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1795 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_8828_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_541 ec99905_8828_1_734) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1294 e (ec99905_8828_1_1600 e)

private theorem ec99905_8828_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_541 ec99905_8828_1_734) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1797 e (ec99905_8828_1_367 e)

private theorem ec99905_8828_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_252 e) ec99905_8828_1_543 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_487 ec99905_8828_1_543) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_487 ec99905_8828_1_543 (ec99905_8828_1_1784 e)

private theorem ec99905_8828_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1044 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_971 ec99905_8828_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_971 ec99905_8828_1_1044 Bool.false Bool.false (ec99905_8828_1_1779 e ec_h0)

private theorem ec99905_8828_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_325 e) (ec99905_8828_1_274 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_596 ec99905_8828_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1305 e (ec99905_8828_1_1607 e)

private theorem ec99905_8828_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3932159)) ec99905_8828_1_787) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_787 Bool.true (nat_lit 3932159) (ec99905_8828_1_1790 e ec_h0)

private theorem ec99905_8828_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_596 ec99905_8828_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1801 e (ec99905_8828_1_279 e)

private theorem ec99905_8828_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_896 ec99905_8828_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_896 ec99905_8828_1_809 Bool.false Bool.false (ec99905_8828_1_1794 e)

private theorem ec99905_8828_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1013 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_693 ec99905_8828_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_693 ec99905_8828_1_1013 Bool.false Bool.false (ec99905_8828_1_1792 e)

private theorem ec99905_8828_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_37 ec99905_8828_1_238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_706 ec99905_8828_1_519) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_37 ec99905_8828_1_238 ec99905_8828_1_706 ec99905_8828_1_519 (ec99905_8828_1_1175 e ec99905_8828_1_422 ec99905_8828_1_37 (ec99905_8828_1_1146 e) (ec99905_8828_1_1203 e)) (ec99905_8828_1_1732 e)

private theorem ec99905_8828_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_706 ec99905_8828_1_519) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1806 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_8828_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_887) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_887 Bool.false (nat_lit 3) (ec99905_8828_1_1798 e)

private theorem ec99905_8828_1_1809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_879 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_939 ec99905_8828_1_879) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_939 ec99905_8828_1_879 Bool.false Bool.true (ec99905_8828_1_1793 e ec_h0)

private theorem ec99905_8828_1_1810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) (ec99905_8828_1_502 e)) (Nat.add ec99905_8828_1_468 ec99905_8828_1_495) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1496 e (ec99905_8828_1_1443 e)

private theorem ec99905_8828_1_1811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 7253554899241030973885457407)) ec99905_8828_1_486) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_486 Bool.true (nat_lit 7253554899241030973885457407) (ec99905_8828_1_1796 e)

private theorem ec99905_8828_1_1812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_425 ec99905_8828_1_556) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1560 e (ec99905_8828_1_1365 e)

private theorem ec99905_8828_1_1813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_425 ec99905_8828_1_556) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1812 e (ec99905_8828_1_210 e)

private theorem ec99905_8828_1_1814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_933) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_933 Bool.false (nat_lit 3) (ec99905_8828_1_1803 e)

private theorem ec99905_8828_1_1815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_977 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_796 ec99905_8828_1_977) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_796 ec99905_8828_1_977 Bool.true Bool.true (ec99905_8828_1_1802 e ec_h0)

private theorem ec99905_8828_1_1816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_898 ec99905_8828_1_797) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_898 ec99905_8828_1_797 Bool.false Bool.false (ec99905_8828_1_1808 e)

private theorem ec99905_8828_1_1817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_657 ec99905_8828_1_628) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1468 e (ec99905_8828_1_1486 e)

private theorem ec99905_8828_1_1818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_657 ec99905_8828_1_628) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1817 e (ec99905_8828_1_211 e)

private theorem ec99905_8828_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 262143999)) ec99905_8828_1_855) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_855 Bool.false (nat_lit 262143999) (ec99905_8828_1_1807 e)

private theorem ec99905_8828_1_1820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_31 ec99905_8828_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_711 ec99905_8828_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_31 ec99905_8828_1_65 ec99905_8828_1_711 ec99905_8828_1_507 (ec99905_8828_1_1175 e ec99905_8828_1_438 ec99905_8828_1_31 (ec99905_8828_1_1149 e) (ec99905_8828_1_1177 e)) (ec99905_8828_1_1774 e)

private theorem ec99905_8828_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_711 ec99905_8828_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1820 e ec99905_8828_1_102

private theorem ec99905_8828_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 1310719)) ec99905_8828_1_733) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_733 Bool.false (nat_lit 1310719) (ec99905_8828_1_1813 e)

private theorem ec99905_8828_1_1823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_758 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_510 ec99905_8828_1_758) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_510 ec99905_8828_1_758 Bool.true Bool.true (ec99905_8828_1_1811 e)

private theorem ec99905_8828_1_1824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_633 ec99905_8828_1_639) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1506 e (ec99905_8828_1_1460 e)

private theorem ec99905_8828_1_1825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_967 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_935 ec99905_8828_1_967) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_935 ec99905_8828_1_967 Bool.false Bool.false (ec99905_8828_1_1814 e)

private theorem ec99905_8828_1_1826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_671 ec99905_8828_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1319 e (ec99905_8828_1_1631 e)

private theorem ec99905_8828_1_1827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_867) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_867 Bool.false (nat_lit 65535999) (ec99905_8828_1_1818 e)

private theorem ec99905_8828_1_1828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_856) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_856 Bool.false (nat_lit 65535999) (ec99905_8828_1_1821 e)

private theorem ec99905_8828_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_860 ec99905_8828_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_860 ec99905_8828_1_861 Bool.false Bool.false (ec99905_8828_1_1819 e)

private theorem ec99905_8828_1_1830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_627 ec99905_8828_1_598) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1498 e (ec99905_8828_1_1482 e)

private theorem ec99905_8828_1_1831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_627 ec99905_8828_1_598) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1830 e (ec99905_8828_1_209 e)

private theorem ec99905_8828_1_1832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_352 e) ec99905_8828_1_624 → @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_863 ec99905_8828_1_624) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_318 e) (ec99905_8828_1_352 e) ec99905_8828_1_863 ec99905_8828_1_624 (ec99905_8828_1_1824 e)

private theorem ec99905_8828_1_1833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_671 ec99905_8828_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1826 e (ec99905_8828_1_1171 e ec_h0)

private theorem ec99905_8828_1_1834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_715 ec99905_8828_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1226 e (ec99905_8828_1_1761 e)

private theorem ec99905_8828_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_8828_1_843) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_843 Bool.false (nat_lit 65535) (ec99905_8828_1_1831 e)

private theorem ec99905_8828_1_1836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_874 ec99905_8828_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_874 ec99905_8828_1_1008 Bool.false Bool.false (ec99905_8828_1_1827 e)

private theorem ec99905_8828_1_1837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_529 ec99905_8828_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1638 e (ec99905_8828_1_1335 e)

private theorem ec99905_8828_1_1838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (Nat.add (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_401 ec99905_8828_1_202) (Nat.mul (nat_lit 18) ec99905_8828_1_421))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1576 e (ec99905_8828_1_1401 e)

private theorem ec99905_8828_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (Nat.add (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Nat.mul (Nat.succ (nat_lit 3)) (Nat.add (ec99905_8828_1_401 ec99905_8828_1_202) (Nat.mul (nat_lit 18) ec99905_8828_1_421))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1838 e (nat_lit 3)

private theorem ec99905_8828_1_1840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290142196707511001997640128) ec99905_8828_1_390 (ec99905_8828_1_1118 e)) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) Bool.true → @LT.lt Real Real.instLT ec99905_8828_1_94 (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1839 e ((by decide +kernel))

private theorem ec99905_8828_1_1841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_529 ec99905_8828_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1837 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_974) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_974 Bool.false (nat_lit 65535999) (ec99905_8828_1_1833 e ec_h0)

private theorem ec99905_8828_1_1843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec99905_8828_1_829) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_829 Bool.false (nat_lit 294911999) (ec99905_8828_1_1841 e ec_h0)

private theorem ec99905_8828_1_1844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_647 ec99905_8828_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1128 e (ec99905_8828_1_695 e) (ec99905_8828_1_666 e) ec99905_8828_1_647 ec99905_8828_1_731 (ec99905_8828_1_1123 e ec99905_8828_1_373 (ec99905_8828_1_695 e) (ec99905_8828_1_1089 e) (ec99905_8828_1_1201 e)) (ec99905_8828_1_1810 e)

private theorem ec99905_8828_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_647 ec99905_8828_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1844 e (ec99905_8828_1_667 e)

private theorem ec99905_8828_1_1846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1122 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_337 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_468 ec99905_8828_1_433) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1495 e (ec99905_8828_1_1534 e)

private theorem ec99905_8828_1_1847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_585 ec99905_8828_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1624 e (ec99905_8828_1_1389 e)

private theorem ec99905_8828_1_1848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_585 ec99905_8828_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1847 e (ec99905_8828_1_642 e)

private theorem ec99905_8828_1_1849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1000 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_834 ec99905_8828_1_1000) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_834 ec99905_8828_1_1000 Bool.false Bool.true (ec99905_8828_1_1843 e ec_h0)

private theorem ec99905_8828_1_1850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_216 ec99905_8828_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_455 ec99905_8828_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1507 e (ec99905_8828_1_1533 e)

private theorem ec99905_8828_1_1851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_455 ec99905_8828_1_440) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1850 e ec99905_8828_1_326

private theorem ec99905_8828_1_1852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_626 ec99905_8828_1_557) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1450 e (ec99905_8828_1_1583 e)

private theorem ec99905_8828_1_1853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_907) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_907 Bool.false (nat_lit 3) (ec99905_8828_1_1845 e)

private theorem ec99905_8828_1_1854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_850) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_850 Bool.false (nat_lit 65535999) (ec99905_8828_1_1848 e)

private theorem ec99905_8828_1_1855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_710) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_710 Bool.false (nat_lit 3) (ec99905_8828_1_1851 e)

private theorem ec99905_8828_1_1856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_584 ec99905_8828_1_594) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1547 e (ec99905_8828_1_1508 e)

private theorem ec99905_8828_1_1857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_913 ec99905_8828_1_835) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_913 ec99905_8828_1_835 Bool.false Bool.false (ec99905_8828_1_1853 e)

private theorem ec99905_8828_1_1858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_539 e) ec99905_8828_1_508 → @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_826 ec99905_8828_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_368 e) (ec99905_8828_1_539 e) ec99905_8828_1_826 ec99905_8828_1_508 (ec99905_8828_1_1852 e)

private theorem ec99905_8828_1_1859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_402 e) (ec99905_8828_1_430 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_580 ec99905_8828_1_770) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1339 e (ec99905_8828_1_1694 e)

private theorem ec99905_8828_1_1860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_580 ec99905_8828_1_770) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1859 e (ec99905_8828_1_367 e)

private theorem ec99905_8828_1_1861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_853 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_718 ec99905_8828_1_853) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_718 ec99905_8828_1_853 Bool.false Bool.false (ec99905_8828_1_1855 e)

private theorem ec99905_8828_1_1862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_481 ec99905_8828_1_638) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1682 e (ec99905_8828_1_1369 e)

private theorem ec99905_8828_1_1863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_481 ec99905_8828_1_638) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1862 e (ec99905_8828_1_195 e ec_h0)

private theorem ec99905_8828_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_8828_1_904) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1135 e ec99905_8828_1_904 Bool.false (nat_lit 3) (ec99905_8828_1_1860 e)

private theorem ec99905_8828_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_255 e) ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_531 ec99905_8828_1_713) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1338 e (ec99905_8828_1_1736 e)

private theorem ec99905_8828_1_1866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_531 ec99905_8828_1_713) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1865 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_8828_1_255 e)).2.1 (ec99905_8828_1_236 e))

private theorem ec99905_8828_1_1867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_818) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_818 Bool.false (nat_lit 32767999) (ec99905_8828_1_1863 e ec_h0)

private theorem ec99905_8828_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_910 ec99905_8828_1_822) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_910 ec99905_8828_1_822 Bool.false Bool.false (ec99905_8828_1_1864 e)

private theorem ec99905_8828_1_1869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.mul (Nat.succ (nat_lit 287)) ec99905_8828_1_862) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1106 e ec99905_8828_1_862 Bool.true (nat_lit 287) (ec99905_8828_1_1866 e)

private theorem ec99905_8828_1_1870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_905 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_821 ec99905_8828_1_905) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_821 ec99905_8828_1_905 Bool.false Bool.true (ec99905_8828_1_1867 e ec_h0)

private theorem ec99905_8828_1_1871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_661 ec99905_8828_1_880) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1386 e (ec99905_8828_1_1721 e)

private theorem ec99905_8828_1_1872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_661 ec99905_8828_1_880) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1871 e (ec99905_8828_1_838 e ec_h0)

private theorem ec99905_8828_1_1873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_762 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_866 ec99905_8828_1_762) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_866 ec99905_8828_1_762 Bool.true Bool.true (ec99905_8828_1_1869 e)

private theorem ec99905_8828_1_1874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_93 e) ec99905_8828_1_251) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1479 e (ec99905_8828_1_1648 e)

private theorem ec99905_8828_1_1875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_621 ec99905_8828_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1569 e (ec99905_8828_1_1559 e)

private theorem ec99905_8828_1_1876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_621 ec99905_8828_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1875 e (ec99905_8828_1_209 e)

private theorem ec99905_8828_1_1877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_966) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_966 Bool.false (nat_lit 65535999) (ec99905_8828_1_1872 e ec_h0)

private theorem ec99905_8828_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_346 e) ec99905_8828_1_262) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1380 e (ec99905_8828_1_1749 e)

private theorem ec99905_8828_1_1879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_736 ec99905_8828_1_428) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1654 e ec_h0 (ec99905_8828_1_1483 e)

private theorem ec99905_8828_1_1880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_8828_1_841) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_841 Bool.false (nat_lit 65535) (ec99905_8828_1_1876 e)

private theorem ec99905_8828_1_1881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_864 ec99905_8828_1_622) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1727 e (ec99905_8828_1_1431 e)

private theorem ec99905_8828_1_1882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_535 ec99905_8828_1_643) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1735 e (ec99905_8828_1_1422 e)

private theorem ec99905_8828_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_535 ec99905_8828_1_643) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1882 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_864 ec99905_8828_1_622) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1881 e (ec99905_8828_1_837 e ec_h0)

private theorem ec99905_8828_1_1885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_865 ec99905_8828_1_1032) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_865 ec99905_8828_1_1032 Bool.true Bool.false (ec99905_8828_1_1879 e ec_h0)

private theorem ec99905_8828_1_1886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_847 ec99905_8828_1_858) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_847 ec99905_8828_1_858 Bool.false Bool.false (ec99905_8828_1_1880 e)

private theorem ec99905_8828_1_1887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 393215999)) ec99905_8828_1_828) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_828 Bool.false (nat_lit 393215999) (ec99905_8828_1_1883 e ec_h0)

private theorem ec99905_8828_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_955) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_955 Bool.false (nat_lit 32767999) (ec99905_8828_1_1884 e ec_h0)

private theorem ec99905_8828_1_1889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_568 ec99905_8828_1_563) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1594 e (ec99905_8828_1_1581 e)

private theorem ec99905_8828_1_1890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_568 ec99905_8828_1_563) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1889 e ec99905_8828_1_19

private theorem ec99905_8828_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_623 ec99905_8828_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1526 e (ec99905_8828_1_1659 e)

private theorem ec99905_8828_1_1892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1026 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_836 ec99905_8828_1_1026) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_836 ec99905_8828_1_1026 Bool.false Bool.false (ec99905_8828_1_1887 e ec_h0)

private theorem ec99905_8828_1_1893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (ec99905_8828_1_444 ec99905_8828_1_249) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (Nat.add (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_444 ec99905_8828_1_249) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533) (ec99905_8828_1_444 ec99905_8828_1_249) (ec99905_8828_1_1874 e)

private theorem ec99905_8828_1_1894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_799) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_799 Bool.false (nat_lit 32767999) (ec99905_8828_1_1890 e)

private theorem ec99905_8828_1_1895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_768 ec99905_8828_1_740) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1596 e (ec99905_8828_1_1606 e ec_h0)

private theorem ec99905_8828_1_1896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (ec99905_8828_1_460 ec99905_8828_1_237) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (Nat.add (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_460 ec99905_8828_1_237) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534) (ec99905_8828_1_460 ec99905_8828_1_237) (ec99905_8828_1_1878 e)

private theorem ec99905_8828_1_1897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_589 ec99905_8828_1_593) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1625 e (ec99905_8828_1_1580 e)

private theorem ec99905_8828_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_539 e) ec99905_8828_1_501 → @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_823 ec99905_8828_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_368 e) (ec99905_8828_1_539 e) ec99905_8828_1_823 ec99905_8828_1_501 (ec99905_8828_1_1891 e)

private theorem ec99905_8828_1_1899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_943 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_805 ec99905_8828_1_943) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_805 ec99905_8828_1_943 Bool.false Bool.false (ec99905_8828_1_1894 e)

private theorem ec99905_8828_1_1900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_498 ec99905_8828_1_582) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1671 e (ec99905_8828_1_1551 e)

private theorem ec99905_8828_1_1901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_545 ec99905_8828_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1620 e (ec99905_8828_1_1618 e)

private theorem ec99905_8828_1_1902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_545 ec99905_8828_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1901 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec99905_8828_1_772) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_772 Bool.false (nat_lit 294911999) (ec99905_8828_1_1902 e)

private theorem ec99905_8828_1_1904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_896 ec99905_8828_1_809) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1804 e (ec99905_8828_1_1437 e)

private theorem ec99905_8828_1_1905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_849 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_784 ec99905_8828_1_849) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_784 ec99905_8828_1_849 Bool.false Bool.false (ec99905_8828_1_1903 e)

private theorem ec99905_8828_1_1906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_995 ec99905_8828_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_995 ec99905_8828_1_1003 Bool.false Bool.false (ec99905_8828_1_1904 e)

private theorem ec99905_8828_1_1907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_875 ec99905_8828_1_890) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1740 e (ec99905_8828_1_1568 e)

private theorem ec99905_8828_1_1908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_764 ec99905_8828_1_722) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1590 e (ec99905_8828_1_1729 e)

private theorem ec99905_8828_1_1909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_775 ec99905_8828_1_463) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1762 e ec_h0 (ec99905_8828_1_1555 e)

private theorem ec99905_8828_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_893 ec99905_8828_1_998) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_893 ec99905_8828_1_998 Bool.true Bool.false (ec99905_8828_1_1909 e ec_h0)

private theorem ec99905_8828_1_1911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_548 ec99905_8828_1_471) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1616 e (ec99905_8828_1_1724 e)

private theorem ec99905_8828_1_1912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_469 ec99905_8828_1_548) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1746 e (ec99905_8828_1_1597 e)

private theorem ec99905_8828_1_1913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_346 e)) (ec99905_8828_1_341 e ec99905_8828_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_561 ec99905_8828_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1414 e (ec99905_8828_1_1846 e)

private theorem ec99905_8828_1_1914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_561 ec99905_8828_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1913 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_8828_1_337 e)).2.1 ((ec99905_8828_1_315 e).1 (ec99905_8828_1_236 e) (ec99905_8828_1_244 e ec_h0)))

private theorem ec99905_8828_1_1915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_573 ec99905_8828_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1675 e (ec99905_8828_1_1660 e)

private theorem ec99905_8828_1_1916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_573 ec99905_8828_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1915 e ec99905_8828_1_19

private theorem ec99905_8828_1_1917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_8828_1_872) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1135 e ec99905_8828_1_872 Bool.true (nat_lit 19) (ec99905_8828_1_1914 e ec_h0)

private theorem ec99905_8828_1_1918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_800) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_800 Bool.false (nat_lit 65535999) (ec99905_8828_1_1916 e)

private theorem ec99905_8828_1_1919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_898 ec99905_8828_1_797) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1816 e (ec99905_8828_1_1536 e)

private theorem ec99905_8828_1_1920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_489 ec99905_8828_1_538) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1730 e (ec99905_8828_1_1649 e)

private theorem ec99905_8828_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_489 ec99905_8828_1_538) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1920 e ec99905_8828_1_161

private theorem ec99905_8828_1_1922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_863 ec99905_8828_1_624) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1832 e (ec99905_8828_1_1514 e)

private theorem ec99905_8828_1_1923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_571 ec99905_8828_1_839) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1584 e (ec99905_8828_1_1789 e)

private theorem ec99905_8828_1_1924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_571 ec99905_8828_1_839) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1923 e ec99905_8828_1_160

private theorem ec99905_8828_1_1925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_863 ec99905_8828_1_624) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1922 e (ec99905_8828_1_837 e ec_h0)

private theorem ec99905_8828_1_1926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_503 ec99905_8828_1_575) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1764 e (ec99905_8828_1_1627 e)

private theorem ec99905_8828_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_946 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_806 ec99905_8828_1_946) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_806 ec99905_8828_1_946 Bool.false Bool.false (ec99905_8828_1_1918 e)

private theorem ec99905_8828_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_718 ec99905_8828_1_853) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1861 e (ec99905_8828_1_1429 e)

private theorem ec99905_8828_1_1929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_525 ec99905_8828_1_470) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1668 e (ec99905_8828_1_1726 e)

private theorem ec99905_8828_1_1930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_525 ec99905_8828_1_470) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1929 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_8828_1_1931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 383999)) ec99905_8828_1_741) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_741 Bool.false (nat_lit 383999) (ec99905_8828_1_1921 e)

private theorem ec99905_8828_1_1932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_991 ec99905_8828_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1109 e ec99905_8828_1_991 ec99905_8828_1_1023 Bool.false Bool.false (ec99905_8828_1_1919 e)

private theorem ec99905_8828_1_1933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_942) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_942 Bool.false (nat_lit 32767999) (ec99905_8828_1_1924 e)

private theorem ec99905_8828_1_1934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_954) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_954 Bool.false (nat_lit 65535999) (ec99905_8828_1_1925 e ec_h0)

private theorem ec99905_8828_1_1935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_542 ec99905_8828_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1712 e (ec99905_8828_1_1709 e)

private theorem ec99905_8828_1_1936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_897 ec99905_8828_1_899) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1755 e (ec99905_8828_1_1655 e)

private theorem ec99905_8828_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_542 ec99905_8828_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1935 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 5233919)) ec99905_8828_1_737) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_737 Bool.true (nat_lit 5233919) (ec99905_8828_1_1930 e)

private theorem ec99905_8828_1_1939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1007 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_759 ec99905_8828_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_759 ec99905_8828_1_1007 Bool.false Bool.false (ec99905_8828_1_1931 e)

private theorem ec99905_8828_1_1940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_811 ec99905_8828_1_773) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1690 e (ec99905_8828_1_1723 e ec_h0)

private theorem ec99905_8828_1_1941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_956 ec99905_8828_1_970) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_956 ec99905_8828_1_970 Bool.false Bool.false (ec99905_8828_1_1934 e ec_h0)

private theorem ec99905_8828_1_1942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 393215999)) ec99905_8828_1_771) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_771 Bool.false (nat_lit 393215999) (ec99905_8828_1_1937 e)

private theorem ec99905_8828_1_1943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_693 ec99905_8828_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1805 e (ec99905_8828_1_1601 e)

private theorem ec99905_8828_1_1944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_980 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_748 ec99905_8828_1_980) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_748 ec99905_8828_1_980 Bool.true Bool.false (ec99905_8828_1_1938 e)

private theorem ec99905_8828_1_1945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_913 ec99905_8828_1_835) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1857 e (ec99905_8828_1_1500 e)

private theorem ec99905_8828_1_1946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_783 ec99905_8828_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_783 ec99905_8828_1_997 Bool.false Bool.false (ec99905_8828_1_1942 e)

private theorem ec99905_8828_1_1947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_469 ec99905_8828_1_548) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1912 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 294911998)) ec99905_8828_1_744) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_744 Bool.true (nat_lit 294911998) (ec99905_8828_1_1947 e ec_h0)

private theorem ec99905_8828_1_1949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_494 ec99905_8828_1_523) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1769 e (ec99905_8828_1_1728 e)

private theorem ec99905_8828_1_1950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_487 ec99905_8828_1_543) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1799 e (ec99905_8828_1_1678 e)

private theorem ec99905_8828_1_1951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_543 ec99905_8828_1_484) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1708 e (ec99905_8828_1_1783 e)

private theorem ec99905_8828_1_1952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_578 ec99905_8828_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1567 e (ec99905_8828_1_1856 e)

private theorem ec99905_8828_1_1953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_504 ec99905_8828_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1788 e (ec99905_8828_1_1747 e)

private theorem ec99905_8828_1_1954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_504 ec99905_8828_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1953 e ec99905_8828_1_161

private theorem ec99905_8828_1_1955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_803 ec99905_8828_1_739) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1686 e (ec99905_8828_1_1822 e)

private theorem ec99905_8828_1_1956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_567 ec99905_8828_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1662 e (ec99905_8828_1_1834 e)

private theorem ec99905_8828_1_1957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_567 ec99905_8828_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1956 e ec99905_8828_1_160

private theorem ec99905_8828_1_1958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_530 ec99905_8828_1_490) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1763 e (ec99905_8828_1_1782 e)

private theorem ec99905_8828_1_1959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_530 ec99905_8828_1_490) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1958 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_8828_1_1960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 767999)) ec99905_8828_1_753) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_753 Bool.false (nat_lit 767999) (ec99905_8828_1_1954 e)

private theorem ec99905_8828_1_1961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_854 ec99905_8828_1_848) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1770 e (ec99905_8828_1_1777 e)

private theorem ec99905_8828_1_1962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_944) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_944 Bool.false (nat_lit 65535999) (ec99905_8828_1_1957 e)

private theorem ec99905_8828_1_1963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 9157119)) ec99905_8828_1_745) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_745 Bool.true (nat_lit 9157119) (ec99905_8828_1_1959 e)

private theorem ec99905_8828_1_1964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1009 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_763 ec99905_8828_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_763 ec99905_8828_1_1009 Bool.false Bool.false (ec99905_8828_1_1960 e)

private theorem ec99905_8828_1_1965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (Nat.add (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_444 ec99905_8828_1_249) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1893 e (ec99905_8828_1_1510 e)

private theorem ec99905_8828_1_1966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (Nat.add (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Nat.mul (Nat.succ (nat_lit 32767999)) (Nat.add (ec99905_8828_1_444 ec99905_8828_1_249) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1965 e (nat_lit 32767999)

private theorem ec99905_8828_1_1967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1966 e ((by decide +kernel))

private theorem ec99905_8828_1_1968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_826 ec99905_8828_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1858 e (ec99905_8828_1_1653 e)

private theorem ec99905_8828_1_1969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_826 ec99905_8828_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1968 e (ec99905_8828_1_987 e ec_h0)

private theorem ec99905_8828_1_1970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_910 ec99905_8828_1_822) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1868 e (ec99905_8828_1_1623 e)

private theorem ec99905_8828_1_1971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_487 ec99905_8828_1_543) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1950 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_914) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_914 Bool.false (nat_lit 32767999) (ec99905_8828_1_1969 e ec_h0)

private theorem ec99905_8828_1_1973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1001 ec99905_8828_1_1031) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1001 ec99905_8828_1_1031 Bool.false Bool.false (ec99905_8828_1_1970 e)

private theorem ec99905_8828_1_1974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 393215998)) ec99905_8828_1_754) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_754 Bool.true (nat_lit 393215998) (ec99905_8828_1_1971 e ec_h0)

private theorem ec99905_8828_1_1975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_886 ec99905_8828_1_975) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1754 e ec_h0 (ec99905_8828_1_1842 e ec_h0)

private theorem ec99905_8828_1_1976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_979 ec99905_8828_1_957) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1593 e ec_h0 (ec99905_8828_1_1888 e ec_h0)

private theorem ec99905_8828_1_1977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (Nat.add (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_460 ec99905_8828_1_237) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1896 e (ec99905_8828_1_1578 e)

private theorem ec99905_8828_1_1978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (Nat.add (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Nat.mul (Nat.succ (nat_lit 65535999)) (Nat.add (ec99905_8828_1_460 ec99905_8828_1_237) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1977 e (nat_lit 65535999)

private theorem ec99905_8828_1_1979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1978 e ((by decide +kernel))

private theorem ec99905_8828_1_1980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_866 ec99905_8828_1_762) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1873 e (ec99905_8828_1_1718 e ec_h0)

private theorem ec99905_8828_1_1981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_860 ec99905_8828_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1829 e (ec99905_8828_1_1828 e)

private theorem ec99905_8828_1_1982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1010 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_981 ec99905_8828_1_1010) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_981 ec99905_8828_1_1010 Bool.true Bool.true (ec99905_8828_1_1980 e ec_h0)

private theorem ec99905_8828_1_1983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_965 ec99905_8828_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1387 e (ec99905_8828_1_1945 e)

private theorem ec99905_8828_1_1984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_610 ec99905_8828_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1519 e (ec99905_8828_1_1911 e)

private theorem ec99905_8828_1_1985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_610 ec99905_8828_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1984 e (ec99905_8828_1_369 e)

private theorem ec99905_8828_1_1986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_579 ec99905_8828_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1646 e (ec99905_8828_1_1897 e)

private theorem ec99905_8828_1_1987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1050 ec99905_8828_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1050 ec99905_8828_1_1012 Bool.false Bool.false (ec99905_8828_1_1983 e)

private theorem ec99905_8828_1_1988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_911 ec99905_8828_1_953) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1713 e (ec99905_8828_1_1895 e ec_h0)

private theorem ec99905_8828_1_1989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_747 ec99905_8828_1_947) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1632 e (ec99905_8828_1_1908 e)

private theorem ec99905_8828_1_1990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_478 ec99905_8828_1_968) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1561 e (ec99905_8828_1_1928 e)

private theorem ec99905_8828_1_1991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_823 ec99905_8828_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1898 e (ec99905_8828_1_1752 e)

private theorem ec99905_8828_1_1992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_823 ec99905_8828_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1991 e (ec99905_8828_1_987 e ec_h0)

private theorem ec99905_8828_1_1993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_915) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_915 Bool.false (nat_lit 65535999) (ec99905_8828_1_1992 e ec_h0)

private theorem ec99905_8828_1_1994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_986 ec99905_8828_1_996) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1436 e (ec99905_8828_1_1961 e)

private theorem ec99905_8828_1_1995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_613 ec99905_8828_1_751) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1591 e (ec99905_8828_1_1951 e)

private theorem ec99905_8828_1_1996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_613 ec99905_8828_1_751) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1995 e (ec99905_8828_1_369 e)

private theorem ec99905_8828_1_1997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_859 ec99905_8828_1_1004) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1791 e (ec99905_8828_1_1907 e)

private theorem ec99905_8828_1_1998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_847 ec99905_8828_1_858) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1886 e (ec99905_8828_1_1854 e)

private theorem ec99905_8828_1_1999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_892 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_909 ec99905_8828_1_892) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_909 ec99905_8828_1_892 Bool.true Bool.true (ec99905_8828_1_1996 e)

private theorem ec99905_8828_1_2000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1051 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1039 ec99905_8828_1_1051) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1039 ec99905_8828_1_1051 Bool.false Bool.false (ec99905_8828_1_1997 e)

private theorem ec99905_8828_1_2001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_878 ec99905_8828_1_743) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1647 e ec_h0 (ec99905_8828_1_1949 e)

private theorem ec99905_8828_1_2002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_784 ec99905_8828_1_849) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1905 e (ec99905_8828_1_1835 e)

private theorem ec99905_8828_1_2003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1016 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_983 ec99905_8828_1_1016) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_983 ec99905_8828_1_1016 Bool.true Bool.true (ec99905_8828_1_2001 e ec_h0)

private theorem ec99905_8828_1_2004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_939 ec99905_8828_1_879) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1809 e ec_h0 (ec99905_8828_1_1917 e ec_h0)

private theorem ec99905_8828_1_2005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_989 ec99905_8828_1_999) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1466 e (ec99905_8828_1_1981 e)

private theorem ec99905_8828_1_2006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_793 ec99905_8828_1_960) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1741 e (ec99905_8828_1_1955 e)

private theorem ec99905_8828_1_2007 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_935 ec99905_8828_1_967) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1825 e (ec99905_8828_1_1940 e ec_h0)

private theorem ec99905_8828_1_2008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_874 ec99905_8828_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1836 e (ec99905_8828_1_1936 e)

private theorem ec99905_8828_1_2009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1056 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1045 ec99905_8828_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1045 ec99905_8828_1_1056 Bool.false Bool.false (ec99905_8828_1_2008 e)

private theorem ec99905_8828_1_2010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_510 ec99905_8828_1_758) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1823 e (ec99905_8828_1_1963 e)

private theorem ec99905_8828_1_2011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_956 ec99905_8828_1_970) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1941 e ec_h0 (ec99905_8828_1_1877 e ec_h0)

private theorem ec99905_8828_1_2012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_865 ec99905_8828_1_1032) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1885 e ec_h0 (ec99905_8828_1_1943 e)

private theorem ec99905_8828_1_2013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_971 ec99905_8828_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1800 e ec_h0 (ec99905_8828_1_1976 e ec_h0)

private theorem ec99905_8828_1_2014 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1060 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1057 ec99905_8828_1_1060) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_1057 ec99905_8828_1_1060 Bool.true Bool.false (ec99905_8828_1_2012 e ec_h0)

private theorem ec99905_8828_1_2015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1061 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1073 ec99905_8828_1_1061) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1073 ec99905_8828_1_1061 Bool.false Bool.true (ec99905_8828_1_2013 e ec_h0)

private theorem ec99905_8828_1_2016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_805 ec99905_8828_1_943) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1899 e (ec99905_8828_1_1933 e)

private theorem ec99905_8828_1_2017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_807 ec99905_8828_1_1015) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1642 e ec_h0 (ec99905_8828_1_2004 e ec_h0)

private theorem ec99905_8828_1_2018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_836 ec99905_8828_1_1026) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1892 e ec_h0 (ec99905_8828_1_1975 e ec_h0)

private theorem ec99905_8828_1_2019 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1018 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1042 ec99905_8828_1_1018) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1042 ec99905_8828_1_1018 Bool.true Bool.true (ec99905_8828_1_2017 e ec_h0)

private theorem ec99905_8828_1_2020 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_821 ec99905_8828_1_905) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1870 e ec_h0 (ec99905_8828_1_1985 e)

private theorem ec99905_8828_1_2021 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_806 ec99905_8828_1_946) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1927 e (ec99905_8828_1_1962 e)

private theorem ec99905_8828_1_2022 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_985 ec99905_8828_1_1040) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1639 e ec_h0 (ec99905_8828_1_2011 e ec_h0)

private theorem ec99905_8828_1_2023 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1063 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1074 ec99905_8828_1_1063) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1074 ec99905_8828_1_1063 Bool.false Bool.true (ec99905_8828_1_2022 e ec_h0)

private theorem ec99905_8828_1_2024 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_995 ec99905_8828_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1906 e (ec99905_8828_1_1989 e)

private theorem ec99905_8828_1_2025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_893 ec99905_8828_1_998) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1910 e ec_h0 (ec99905_8828_1_1990 e)

private theorem ec99905_8828_1_2026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_991 ec99905_8828_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1932 e (ec99905_8828_1_1988 e ec_h0)

private theorem ec99905_8828_1_2027 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1037 ec99905_8828_1_1093) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1037 ec99905_8828_1_1093 Bool.true Bool.false (ec99905_8828_1_2025 e ec_h0)

private theorem ec99905_8828_1_2028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1058 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1071 ec99905_8828_1_1058) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_1071 ec99905_8828_1_1058 Bool.false Bool.true (ec99905_8828_1_2026 e ec_h0)

private theorem ec99905_8828_1_2029 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_783 ec99905_8828_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1946 e (ec99905_8828_1_1998 e)

private theorem ec99905_8828_1_2030 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_748 ec99905_8828_1_980) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1944 e (ec99905_8828_1_2002 e)

private theorem ec99905_8828_1_2031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_834 ec99905_8828_1_1000) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1849 e ec_h0 (ec99905_8828_1_2020 e ec_h0)

private theorem ec99905_8828_1_2032 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1001 ec99905_8828_1_1031) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1973 e (ec99905_8828_1_2007 e ec_h0)

private theorem ec99905_8828_1_2033 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_759 ec99905_8828_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1939 e (ec99905_8828_1_2016 e)

private theorem ec99905_8828_1_2034 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1086 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1076 ec99905_8828_1_1086) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1076 ec99905_8828_1_1086 Bool.false Bool.true (ec99905_8828_1_2032 e ec_h0)

private theorem ec99905_8828_1_2035 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1034 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1033 ec99905_8828_1_1034) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1033 ec99905_8828_1_1034 Bool.false Bool.true (ec99905_8828_1_2033 e)

private theorem ec99905_8828_1_2036 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1039 ec99905_8828_1_1051) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2000 e (ec99905_8828_1_1994 e)

private theorem ec99905_8828_1_2037 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1050 ec99905_8828_1_1012) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1987 e (ec99905_8828_1_2006 e)

private theorem ec99905_8828_1_2038 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1045 ec99905_8828_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2009 e (ec99905_8828_1_2005 e)

private theorem ec99905_8828_1_2039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_763 ec99905_8828_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1964 e (ec99905_8828_1_2021 e)

private theorem ec99905_8828_1_2040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_909 ec99905_8828_1_892) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1999 e (ec99905_8828_1_2010 e)

private theorem ec99905_8828_1_2041 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1025 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1011 ec99905_8828_1_1025) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1011 ec99905_8828_1_1025 Bool.true Bool.false (ec99905_8828_1_2040 e)

private theorem ec99905_8828_1_2042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1035 ec99905_8828_1_1049) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1035 ec99905_8828_1_1049 Bool.false Bool.false (ec99905_8828_1_2039 e)

private theorem ec99905_8828_1_2043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1057 ec99905_8828_1_1060) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2014 e ec_h0 (ec99905_8828_1_2024 e)

private theorem ec99905_8828_1_2044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_983 ec99905_8828_1_1016) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2003 e ec_h0 (ec99905_8828_1_2030 e)

private theorem ec99905_8828_1_2045 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) ec99905_8828_1_1148 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1104 e) (Nat.add ec99905_8828_1_1142 ec99905_8828_1_1148) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1109 e ec99905_8828_1_1142 ec99905_8828_1_1148 Bool.true Bool.true (ec99905_8828_1_2043 e ec_h0)

private theorem ec99905_8828_1_2046 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1066 ec99905_8828_1_1115) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1066 ec99905_8828_1_1115 Bool.true Bool.false (ec99905_8828_1_2044 e ec_h0)

private theorem ec99905_8828_1_2047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1037 ec99905_8828_1_1093) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2027 e ec_h0 (ec99905_8828_1_2037 e)

private theorem ec99905_8828_1_2048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1035 ec99905_8828_1_1049) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2042 e (ec99905_8828_1_2018 e ec_h0)

private theorem ec99905_8828_1_2049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) ec99905_8828_1_1193 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1122 e) (Nat.add ec99905_8828_1_1170 ec99905_8828_1_1193) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1134 e ec99905_8828_1_1170 ec99905_8828_1_1193 Bool.true Bool.true (ec99905_8828_1_2047 e ec_h0)

private theorem ec99905_8828_1_2050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1169 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1097 ec99905_8828_1_1169) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1097 ec99905_8828_1_1169 Bool.false Bool.true (ec99905_8828_1_2048 e ec_h0)

private theorem ec99905_8828_1_2051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1033 ec99905_8828_1_1034) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2035 e (ec99905_8828_1_2031 e ec_h0)

private theorem ec99905_8828_1_2052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1167 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1090 ec99905_8828_1_1167) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1090 ec99905_8828_1_1167 Bool.true Bool.true (ec99905_8828_1_2051 e ec_h0)

private theorem ec99905_8828_1_2053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1011 ec99905_8828_1_1025) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2041 e (ec99905_8828_1_2029 e)

private theorem ec99905_8828_1_2054 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1077 ec99905_8828_1_1119) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1077 ec99905_8828_1_1119 Bool.true Bool.false (ec99905_8828_1_2053 e)

private theorem ec99905_8828_1_2055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1066 ec99905_8828_1_1115) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2046 e ec_h0 (ec99905_8828_1_2036 e)

private theorem ec99905_8828_1_2056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1198 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1195 ec99905_8828_1_1198 Bool.true Bool.true (ec99905_8828_1_2055 e ec_h0)

private theorem ec99905_8828_1_2057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1077 ec99905_8828_1_1119) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2054 e (ec99905_8828_1_2038 e)

private theorem ec99905_8828_1_2058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1199 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1196 ec99905_8828_1_1199 Bool.true Bool.true (ec99905_8828_1_2057 e)

private theorem ec99905_8828_1_2059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (ec99905_8828_1_516 e) (ec99905_8828_1_873 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_8828_1_873 e) (ec99905_8828_1_516 e) h

private theorem ec99905_8828_1_2060 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_873 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_8828_1_524 e) (ec99905_8828_1_873 e) (ec99905_8828_1_2059 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_307 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_524 e) (nat_lit 0) ec99905_8828_1_115 (ec99905_8828_1_730 e) (ec99905_8828_1_993 e) (nat_lit 9) ((by decide +kernel)) (ec99905_8828_1_816 e Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_8828_1_728 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_335 e) (nat_lit 0) ec99905_8828_1_81 (ec99905_8828_1_729 e) (ec99905_8828_1_1028 e) (ec99905_8828_1_749 e ec_h0)) (ec99905_8828_1_1145 e)))

private theorem ec99905_8828_1_2061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_873 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_524 e) (ec99905_8828_1_873 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_307 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_524 e) (nat_lit 0) ec99905_8828_1_115 (ec99905_8828_1_730 e) (ec99905_8828_1_993 e) (nat_lit 9) ((by decide +kernel)) Bool.false (ec99905_8828_1_816 e Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_8828_1_728 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_335 e) (nat_lit 0) ec99905_8828_1_81 (ec99905_8828_1_729 e) (ec99905_8828_1_1028 e) ((ec99905_8828_1_312 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_8828_1_72 e) ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (ec99905_8828_1_244 e ec_h0))) (ec99905_8828_1_1145 e))) (ec99905_8828_1_2059 e h)

private theorem ec99905_8828_1_2062 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_804 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ (ec99905_8828_1_869 e).2.2.2.2.2.1 (ec99905_8828_1_2061 e ec_h0 h)

private theorem ec99905_8828_1_2063 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ ec99905_8828_1_808 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec99905_8828_1_812 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_8828_1_873 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec99905_8828_1_869 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_8828_1_296 e)).1) (ec99905_8828_1_2061 e ec_h0 h))

private theorem ec99905_8828_1_2064 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ ec99905_8828_1_808 e (ec99905_8828_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec99905_8828_1_812 e (ec99905_8828_1_344 e)) (ec99905_8828_1_814 e) (ec99905_8828_1_497 e) (ec99905_8828_1_55 (nat_lit 3) (ec99905_8828_1_804 e) (ec99905_8828_1_337 e) (ec99905_8828_1_2063 e ec_h0 h)) (ec99905_8828_1_1979 e (ec99905_8828_1_2058 e (ec99905_8828_1_2050 e ec_h0 (ec99905_8828_1_2023 e ec_h0 (ec99905_8828_1_1182 e ec99905_8828_1_1021 ec99905_8828_1_961 Bool.false Bool.true (ec99905_8828_1_1182 e ec99905_8828_1_941 ec99905_8828_1_929 Bool.false Bool.false (ec99905_8828_1_1187 e ec99905_8828_1_937 Bool.false (nat_lit 65535999) (ec99905_8828_1_1986 e (ec99905_8828_1_2062 e ec_h0 h))) (ec99905_8828_1_1993 e ec_h0)) (ec99905_8828_1_1182 e ec99905_8828_1_792 ec99905_8828_1_765 Bool.true Bool.true (ec99905_8828_1_1187 e ec99905_8828_1_780 Bool.true (nat_lit 65535999) (ec99905_8828_1_1926 e (ec99905_8828_1_2060 e ec_h0 h))) (ec99905_8828_1_1974 e ec_h0))))))))

private theorem ec99905_8828_1_2065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ ec99905_8828_1_808 e (ec99905_8828_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec99905_8828_1_812 e (ec99905_8828_1_112 e)) (ec99905_8828_1_814 e) (ec99905_8828_1_330 e) (ec99905_8828_1_55 (nat_lit 5) (ec99905_8828_1_804 e) (ec99905_8828_1_66 e) (ec99905_8828_1_2063 e ec_h0 h)) (ec99905_8828_1_1967 e (ec99905_8828_1_2056 e ec_h0 (ec99905_8828_1_2052 e ec_h0 (ec99905_8828_1_2015 e ec_h0 (ec99905_8828_1_1158 e ec99905_8828_1_1022 ec99905_8828_1_959 Bool.false Bool.true (ec99905_8828_1_1158 e ec99905_8828_1_940 ec99905_8828_1_928 Bool.false Bool.false (ec99905_8828_1_1161 e ec99905_8828_1_938 Bool.false (nat_lit 32767999) (ec99905_8828_1_1952 e (ec99905_8828_1_2062 e ec_h0 h))) (ec99905_8828_1_1972 e ec_h0)) (ec99905_8828_1_1158 e ec99905_8828_1_790 ec99905_8828_1_760 Bool.true Bool.true (ec99905_8828_1_1161 e ec99905_8828_1_776 Bool.true (nat_lit 32767999) (ec99905_8828_1_1900 e (ec99905_8828_1_2060 e ec_h0 h))) (ec99905_8828_1_1948 e ec_h0))))))))

private theorem ec99905_8828_1_2066 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 221360928884514619440) ec99905_8828_1_187 (ec99905_8828_1_901 e) (Nat.add ec99905_8828_1_781 ec99905_8828_1_936) (ec99905_8828_1_925 e ec99905_8828_1_781 ec99905_8828_1_936 Bool.true Bool.true (ec99905_8828_1_925 e ec99905_8828_1_441 ec99905_8828_1_608 Bool.false Bool.true (ec99905_8828_1_922 e (ec99905_8828_1_346 e) (ec99905_8828_1_47 e) ec99905_8828_1_264 ec99905_8828_1_300 (ec99905_8828_1_917 e ec99905_8828_1_74 (ec99905_8828_1_346 e) (ec99905_8828_1_462 e) (ec99905_8828_1_1141 e)) (ec99905_8828_1_918 e ec99905_8828_1_152 (ec99905_8828_1_47 e) (ec99905_8828_1_791 e) (ec99905_8828_1_1048 e)) (ec99905_8828_1_55 (nat_lit 0) (ec99905_8828_1_337 e) (ec99905_8828_1_13 e) (ec99905_8828_1_750 e ec_h0) (ec99905_8828_1_1699 e (ec99905_8828_1_2045 e ec_h0 (ec99905_8828_1_2028 e ec_h0 (ec99905_8828_1_1982 e ec_h0 (ec99905_8828_1_1109 e ec99905_8828_1_782 ec99905_8828_1_952 Bool.true Bool.true (ec99905_8828_1_1106 e ec99905_8828_1_769 Bool.true (nat_lit 2) (ec99905_8828_1_1527 e (ec99905_8828_1_2064 e ec_h0 h))) (ec99905_8828_1_1109 e ec99905_8828_1_778 ec99905_8828_1_726 Bool.true Bool.true (ec99905_8828_1_1515 e (ec99905_8828_1_2065 e ec_h0 h)) (ec99905_8828_1_1106 e ec99905_8828_1_721 Bool.true (nat_lit 15) (ec99905_8828_1_1691 e (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec99905_8828_1_255 e) ec99905_8828_1_94 (ec99905_8828_1_13 e) (ec99905_8828_1_283 e) (ec99905_8828_1_337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_8828_1_255 e) (nat_lit 18) ec99905_8828_1_61 (ec99905_8828_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_8828_1_354 e) (ec99905_8828_1_255 e) (ec99905_8828_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_8828_1_255 e) ec99905_8828_1_61 (ec99905_8828_1_354 e) ec99905_8828_1_61 (ec99905_8828_1_354 e) (ec99905_8828_1_269 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_8828_1_354 e))) (ec99905_8828_1_269 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_8828_1_337 e)) (ec99905_8828_1_606 e ec_h0) (ec99905_8828_1_1840 e (ec99905_8828_1_2049 e ec_h0 (ec99905_8828_1_2034 e ec_h0 (ec99905_8828_1_2019 e ec_h0 (ec99905_8828_1_1815 e ec_h0 (ec99905_8828_1_1134 e ec99905_8828_1_819 ec99905_8828_1_817 Bool.true Bool.true (ec99905_8828_1_1135 e ec99905_8828_1_815 Bool.true (nat_lit 2) (ec99905_8828_1_1621 e (ec99905_8828_1_2064 e ec_h0 h))) (ec99905_8828_1_1602 e (ec99905_8828_1_2065 e ec_h0 h))))))))))))))))))) (ec99905_8828_1_925 e ec99905_8828_1_288 ec99905_8828_1_447 Bool.true Bool.false (ec99905_8828_1_923 e ec99905_8828_1_265 Bool.true (nat_lit 55340232221128654847) (ec99905_8828_1_921 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_8828_1_916 e)) (ec99905_8828_1_918 e ec99905_8828_1_45 ec99905_8828_1_61 (ec99905_8828_1_374 e) (ec99905_8828_1_1189 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_8828_1_923 e ec99905_8828_1_424 Bool.false (nat_lit 2) (ec99905_8828_1_927 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_221 ec99905_8828_1_309 (ec99905_8828_1_917 e ec99905_8828_1_18 (ec99905_8828_1_252 e) (ec99905_8828_1_166 e) (ec99905_8828_1_1194 e)) (ec99905_8828_1_918 e ec99905_8828_1_168 (ec99905_8828_1_290 e) (ec99905_8828_1_831 e) (ec99905_8828_1_920 e)) (ec99905_8828_1_272 e))))) (ec99905_8828_1_1421 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma toll_le_oai {a : ℝ} (h : a ≤ e.cap) :
    e.toll a 1 ≤ e.quota / 10 := by
  unfold toll
  rw [joint_card]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h le_rfl) le_rfl) (by positivity))
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) (ec99905_8828_1_2066 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.toll_le_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.toll_le_oai
