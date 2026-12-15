-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:40:15.070304+00:00
-- url     : https://prove2.me/submissions/7b30ad1f-faaf-434a-8210-d4d4655afda1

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
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004
import Definitions.hex_2e.hex_cc.Def_OAIQ840LP006
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_2c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add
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
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_b7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_kScale
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large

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
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_771_1_42

private theorem ec99905_771_1_64 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_771_1_41 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_41 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_771_1_41 e)

private theorem ec99905_771_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_25 e) ec99905_771_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_771_1_25 e) ec99905_771_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1

private theorem ec99905_771_1_140 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_771_1_137)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_771_1_137)) ec99905_771_1_137) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_771_1_137

private theorem ec99905_771_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_771_1_141 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_141 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_771_1_141 e)

private theorem ec99905_771_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_143 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_771_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_771_1_143 e)

private theorem ec99905_771_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_771_1_147 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_771_1_147 e))) (ec99905_771_1_147 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_771_1_147 e)

private theorem ec99905_771_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_771_1_148 e) (ec99905_771_1_148 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_771_1_148 e)

private theorem ec99905_771_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_771_1_23 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_771_1_23 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_771_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_23 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_771_1_133 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_771_1_23 e) → @LE.le Real Real.instLE (ec99905_771_1_23 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_771_1_133 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_771_1_23 e) (ec99905_771_1_133 e)

private theorem ec99905_771_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_23 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_771_1_152 e) (ec99905_771_1_23 e) (ec99905_771_1_6 e ec_h0).2 (ec99905_771_1_154 e).1

private theorem ec99905_771_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) ec99905_771_1_32 (ec99905_771_1_198 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_771_1_205 e)

private theorem ec99905_771_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_771_1_205 e)

private theorem ec99905_771_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) ec99905_771_1_31 (ec99905_771_1_200 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_31 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_31 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_771_1_212 e)

private theorem ec99905_771_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) ec99905_771_1_27 (ec99905_771_1_201 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_771_1_215 e)

private theorem ec99905_771_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_771_1_215 e)

private theorem ec99905_771_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_771_1_215 e)

private theorem ec99905_771_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_771_1_215 e)

private theorem ec99905_771_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_771_1_147 e) (ec99905_771_1_167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_771_1_167 e) (ec99905_771_1_147 e) (ec99905_771_1_154 e).2

private theorem ec99905_771_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) ec99905_771_1_28 (ec99905_771_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_771_1_231 e)

private theorem ec99905_771_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) ec99905_771_1_24 ec99905_771_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_771_1_24) (Nat.mul n ec99905_771_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_771_1_231 e) ec99905_771_1_24 ec99905_771_1_68

private theorem ec99905_771_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) ec99905_771_1_30 (ec99905_771_1_235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) ec99905_771_1_33 (ec99905_771_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_239 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_771_1_239 e)

private theorem ec99905_771_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_771_1_239 e)

private theorem ec99905_771_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_771_1_247 e)

private theorem ec99905_771_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_771_1_239 e)

private theorem ec99905_771_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_771_1_247 e)

private theorem ec99905_771_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_63 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) ec99905_771_1_63 (ec99905_771_1_253 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_63 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_771_1_258 e)

private theorem ec99905_771_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_771_1_258 e)

private theorem ec99905_771_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_771_1_258 e)

private theorem ec99905_771_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_771_1_258 e)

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
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE ec99905_771_1_24 (ec99905_771_1_1 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (Nat.add ec99905_771_1_199 ec99905_771_1_191) (ec99905_771_1_224 e ec99905_771_1_199 ec99905_771_1_191 Bool.true Bool.true (ec99905_771_1_224 e ec99905_771_1_163 ec99905_771_1_174 Bool.true Bool.true (ec99905_771_1_222 e (ec99905_771_1_74 e) ec99905_771_1_52 ec99905_771_1_123 ec99905_771_1_94 (ec99905_771_1_221 e (ec99905_771_1_41 e) ec99905_771_1_85 (nat_lit 655360) (ec99905_771_1_220 e ec99905_771_1_3 (ec99905_771_1_41 e) ec99905_771_1_78 (ec99905_771_1_265 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_771_1_215 e) ec99905_771_1_24 ec99905_771_1_59 (nat_lit 1048577) (ec99905_771_1_273 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (Nat.add ec99905_771_1_169 ec99905_771_1_178) (ec99905_771_1_74 e) ec99905_771_1_52 (Nat.mul (nat_lit 655360) ec99905_771_1_83) (Nat.mul (nat_lit 1048577) ec99905_771_1_66) (ec99905_771_1_209 e (ec99905_771_1_41 e) ec99905_771_1_83 (nat_lit 655360) (ec99905_771_1_203 e ec99905_771_1_7 (ec99905_771_1_41 e) ec99905_771_1_87 (ec99905_771_1_263 e))) (ec99905_771_1_208 e ec99905_771_1_24 ec99905_771_1_66 (nat_lit 1048577) (ec99905_771_1_204 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7077892)) (ec99905_771_1_267 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_771_1_205 e) ec99905_771_1_169 ec99905_771_1_178 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_771_1_205 e) (ec99905_771_1_164 e) ec99905_771_1_52 ec99905_771_1_127 ec99905_771_1_98 (ec99905_771_1_208 e (ec99905_771_1_148 e) ec99905_771_1_108 (nat_lit 65536) (ec99905_771_1_204 e ec99905_771_1_18 (ec99905_771_1_148 e) (ec99905_771_1_153 e) (ec99905_771_1_206 e))) (ec99905_771_1_209 e ec99905_771_1_24 ec99905_771_1_65 (nat_lit 1048577) (ec99905_771_1_203 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7077892)) (ec99905_771_1_267 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (Nat.add ec99905_771_1_136 ec99905_771_1_234) (ec99905_771_1_164 e) ec99905_771_1_52 (Nat.mul (nat_lit 65536) ec99905_771_1_132) (Nat.mul (nat_lit 1048577) ec99905_771_1_93) (ec99905_771_1_259 e (ec99905_771_1_148 e) ec99905_771_1_132 (nat_lit 65536) (ec99905_771_1_256 e ec99905_771_1_14 (ec99905_771_1_148 e) (ec99905_771_1_188 e) (ec99905_771_1_274 e))) (ec99905_771_1_262 e ec99905_771_1_24 ec99905_771_1_93 (nat_lit 1048577) (ec99905_771_1_254 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740)) (ec99905_771_1_280 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_771_1_261 e ec99905_771_1_136 ec99905_771_1_234 Bool.false Bool.true (ec99905_771_1_260 e ec99905_771_1_130 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_771_1_258 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_771_1_150 e) (nat_lit 0) ec99905_771_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_771_1_258 e)) (ec99905_771_1_256 e ec99905_771_1_4 (ec99905_771_1_150 e) ec99905_771_1_96 (ec99905_771_1_278 e)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_771_1_41 e) (ec99905_771_1_44 e)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_771_1_167 e) (ec99905_771_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_771_1_147 e) (ec99905_771_1_167 e) (ec99905_771_1_125 e) (ec99905_771_1_227 e)) (ec99905_771_1_281 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_771_1_19 e)).1))) (ec99905_771_1_261 e ec99905_771_1_180 ec99905_771_1_195 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_771_1_258 e) (ec99905_771_1_184 e) ec99905_771_1_52 ec99905_771_1_138 ec99905_771_1_114 (ec99905_771_1_262 e (ec99905_771_1_181 e) ec99905_771_1_134 (nat_lit 65536) (ec99905_771_1_254 e ec99905_771_1_26 (ec99905_771_1_181 e) (ec99905_771_1_225 e) (ec99905_771_1_255 e))) (ec99905_771_1_259 e ec99905_771_1_24 ec99905_771_1_86 (nat_lit 1048577) (ec99905_771_1_256 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740)) (ec99905_771_1_280 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (Nat.add ec99905_771_1_165 ec99905_771_1_173) (ec99905_771_1_184 e) ec99905_771_1_52 (Nat.mul (nat_lit 65536) ec99905_771_1_109) (Nat.mul (nat_lit 1048577) ec99905_771_1_69) (ec99905_771_1_252 e (ec99905_771_1_181 e) ec99905_771_1_109 (nat_lit 65536) (ec99905_771_1_238 e ec99905_771_1_17 (ec99905_771_1_181 e) (ec99905_771_1_197 e) (ec99905_771_1_246 e))) (ec99905_771_1_250 e ec99905_771_1_24 ec99905_771_1_69 (nat_lit 1048577) (ec99905_771_1_241 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596)) (ec99905_771_1_277 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_771_1_247 e) ec99905_771_1_165 ec99905_771_1_173 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_771_1_247 e) (ec99905_771_1_186 e) ec99905_771_1_52 ec99905_771_1_106 ec99905_771_1_99 (ec99905_771_1_250 e (ec99905_771_1_183 e) ec99905_771_1_76 (nat_lit 65536) (ec99905_771_1_241 e ec99905_771_1_8 (ec99905_771_1_183 e) ec99905_771_1_103 (ec99905_771_1_270 e))) (ec99905_771_1_252 e ec99905_771_1_24 ec99905_771_1_71 (nat_lit 1048577) (ec99905_771_1_238 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596)) (ec99905_771_1_277 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (Nat.add ec99905_771_1_142 ec99905_771_1_185) (ec99905_771_1_186 e) ec99905_771_1_52 (Nat.mul (nat_lit 65536) ec99905_771_1_113) (Nat.mul (nat_lit 1048577) ec99905_771_1_67) (ec99905_771_1_249 e (ec99905_771_1_183 e) ec99905_771_1_113 (nat_lit 65536) (ec99905_771_1_243 e ec99905_771_1_15 (ec99905_771_1_183 e) (ec99905_771_1_196 e) (ec99905_771_1_242 e))) (ec99905_771_1_251 e ec99905_771_1_24 ec99905_771_1_67 (nat_lit 1048577) (ec99905_771_1_245 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec99905_771_1_276 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_771_1_239 e) ec99905_771_1_142 ec99905_771_1_185 Bool.true Bool.true (ec99905_771_1_248 e (ec99905_771_1_182 e) ec99905_771_1_24 ec99905_771_1_80 ec99905_771_1_56 (ec99905_771_1_245 e ec99905_771_1_11 (ec99905_771_1_182 e) ec99905_771_1_95 (ec99905_771_1_271 e)) (ec99905_771_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec99905_771_1_182 e) (ec99905_771_1_1 e) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.ell_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec99905_771_1_24 (ec99905_771_1_1 e) h))) (ec99905_771_1_248 e (ec99905_771_1_186 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_182 e) ec99905_771_1_54) ec99905_771_1_128 ec99905_771_1_149 (ec99905_771_1_251 e (ec99905_771_1_183 e) ec99905_771_1_116 (nat_lit 65536) (ec99905_771_1_245 e ec99905_771_1_15 (ec99905_771_1_183 e) (ec99905_771_1_196 e) (ec99905_771_1_242 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_771_1_239 e) (ec99905_771_1_182 e) ec99905_771_1_54 ec99905_771_1_79 ec99905_771_1_88 (ec99905_771_1_243 e ec99905_771_1_11 (ec99905_771_1_182 e) ec99905_771_1_95 (ec99905_771_1_271 e)) (ec99905_771_1_249 e ec99905_771_1_24 ec99905_771_1_56 (nat_lit 1048576) (ec99905_771_1_279 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_771_1_182 e)).2.1 ((ec99905_771_1_157 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_771_1_12 e)).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_771_1_247 e) ec99905_771_1_158 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_771_1_247 e) (ec99905_771_1_181 e) (ec99905_771_1_183 e) ec99905_771_1_117 ec99905_771_1_82 (ec99905_771_1_241 e ec99905_771_1_17 (ec99905_771_1_181 e) (ec99905_771_1_197 e) (ec99905_771_1_246 e)) (ec99905_771_1_238 e ec99905_771_1_8 (ec99905_771_1_183 e) ec99905_771_1_103 (ec99905_771_1_270 e)) (ec99905_771_1_157 e).2.2.1))))) (ec99905_771_1_260 e ec99905_771_1_193 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_771_1_258 e) (ec99905_771_1_192 e) (ec99905_771_1_181 e) ec99905_771_1_177 ec99905_771_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_771_1_258 e) (ec99905_771_1_150 e) (ec99905_771_1_148 e) ec99905_771_1_107 ec99905_771_1_131 (ec99905_771_1_254 e ec99905_771_1_4 (ec99905_771_1_150 e) ec99905_771_1_96 (ec99905_771_1_278 e)) (ec99905_771_1_254 e ec99905_771_1_14 (ec99905_771_1_148 e) (ec99905_771_1_188 e) (ec99905_771_1_274 e))) (ec99905_771_1_256 e ec99905_771_1_26 (ec99905_771_1_181 e) (ec99905_771_1_225 e) (ec99905_771_1_255 e)) (ec99905_771_1_60 e (ec99905_771_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_44 e) ec99905_771_1_50) (ec99905_771_1_181 e) (ec99905_771_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_771_1_129 e (ec99905_771_1_141 e)) (ec99905_771_1_181 e) (ec99905_771_1_194 e) (ec99905_771_1_55 e (ec99905_771_1_141 e) (ec99905_771_1_143 e) (ec99905_771_1_179 e) (ec99905_771_1_194 e) (ec99905_771_1_64 e) (ec99905_771_1_144 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_771_1_141 e) (ec99905_771_1_143 e) ec99905_771_1_24 (ec99905_771_1_143 e) (ec99905_771_1_146 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_771_1_141 e) (ec99905_771_1_41 e) (ec99905_771_1_179 e) (ec99905_771_1_143 e) (ec99905_771_1_194 e) (ec99905_771_1_144 e) (ec99905_771_1_64 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_771_1_141 e) ec99905_771_1_24 (ec99905_771_1_143 e) (ec99905_771_1_143 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_771_1_143 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_771_1_41 e) (ec99905_771_1_44 e) ec99905_771_1_50 (ec99905_771_1_150 e) (ec99905_771_1_148 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_771_1_150 e)) (ec99905_771_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_771_1_19 e) ec99905_771_1_22)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_771_1_205 e) ec99905_771_1_170 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_771_1_205 e) (ec99905_771_1_75 e) (ec99905_771_1_148 e) ec99905_771_1_121 ec99905_771_1_115 (ec99905_771_1_208 e (ec99905_771_1_41 e) ec99905_771_1_90 (nat_lit 10) (ec99905_771_1_204 e ec99905_771_1_7 (ec99905_771_1_41 e) ec99905_771_1_87 (ec99905_771_1_263 e))) (ec99905_771_1_203 e ec99905_771_1_18 (ec99905_771_1_148 e) (ec99905_771_1_153 e) (ec99905_771_1_206 e)) (ec99905_771_1_60 e ec99905_771_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_771_1_24) (ec99905_771_1_148 e) (ec99905_771_1_75 e) (ec99905_771_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_771_1_41 e) (nat_lit 10) ec99905_771_1_24 (ec99905_771_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_771_1_143 e) (ec99905_771_1_41 e) (ec99905_771_1_143 e) (ec99905_771_1_55 e ec99905_771_1_24 (ec99905_771_1_143 e) ec99905_771_1_24 (ec99905_771_1_143 e) (ec99905_771_1_64 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_771_1_24) (ec99905_771_1_146 e)) (ec99905_771_1_64 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_771_1_50 ec99905_771_1_24 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_771_1_22)))))))) (ec99905_771_1_223 e ec99905_771_1_160 Bool.true (nat_lit 655359) (ec99905_771_1_222 e ec99905_771_1_47 (ec99905_771_1_167 e) ec99905_771_1_91 ec99905_771_1_111 (ec99905_771_1_221 e ec99905_771_1_24 ec99905_771_1_70 (nat_lit 6552551424) (ec99905_771_1_220 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17177120410173440)) (ec99905_771_1_268 e))) (ec99905_771_1_218 e ec99905_771_1_16 (ec99905_771_1_167 e) (ec99905_771_1_156 e) (ec99905_771_1_219 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec99905_771_1_47 (ec99905_771_1_147 e) (ec99905_771_1_167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (Nat.add ec99905_771_1_168 ec99905_771_1_187) ec99905_771_1_47 (ec99905_771_1_147 e) (Nat.mul (nat_lit 6552551424) ec99905_771_1_68) (ec99905_771_1_53 ec99905_771_1_21) (ec99905_771_1_237 e (nat_lit 6552551424) (ec99905_771_1_275 e)) (ec99905_771_1_232 e ec99905_771_1_21 (ec99905_771_1_147 e) (ec99905_771_1_190 e) (ec99905_771_1_230 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_771_1_231 e) ec99905_771_1_168 ec99905_771_1_187 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_771_1_231 e) ec99905_771_1_151 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_771_1_231 e) ec99905_771_1_48 (ec99905_771_1_162 e) ec99905_771_1_97 ec99905_771_1_92 (ec99905_771_1_233 e ec99905_771_1_24 ec99905_771_1_58 (nat_lit 100000) (ec99905_771_1_232 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_771_1_272 e))) (ec99905_771_1_228 e ec99905_771_1_10 (ec99905_771_1_162 e) ec99905_771_1_104 (ec99905_771_1_266 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (Nat.add ec99905_771_1_175 ec99905_771_1_172) ec99905_771_1_48 (ec99905_771_1_162 e) (Nat.mul (nat_lit 100000) ec99905_771_1_57) (ec99905_771_1_39 ec99905_771_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_771_1_212 e) ec99905_771_1_24 ec99905_771_1_57 (nat_lit 100000) (ec99905_771_1_211 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_771_1_269 e))) (ec99905_771_1_214 e ec99905_771_1_9 (ec99905_771_1_162 e) ec99905_771_1_77 (ec99905_771_1_264 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_771_1_212 e) ec99905_771_1_175 ec99905_771_1_172 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_771_1_212 e) ec99905_771_1_166 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_771_1_212 e) ec99905_771_1_42 (ec99905_771_1_45 e) ec99905_771_1_81 ec99905_771_1_112 (ec99905_771_1_217 e ec99905_771_1_24 ec99905_771_1_61 (nat_lit 100) (ec99905_771_1_214 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_771_1_269 e))) (ec99905_771_1_211 e ec99905_771_1_20 (ec99905_771_1_45 e) (ec99905_771_1_189 e) (ec99905_771_1_210 e)) (ec99905_771_1_62 ec99905_771_1_145 (ec99905_771_1_45 e) (ec99905_771_1_62 ec99905_771_1_137 ec99905_771_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_771_1_137 ec99905_771_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_771_1_137 ec99905_771_1_24 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_771_1_145 ec99905_771_1_137 ec99905_771_1_140.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_771_1_139 (ec99905_771_1_25 e) (ec99905_771_1_6 e ec_h0).1 ec99905_771_1_140.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_771_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_771_1_45 e)) (ec99905_771_1_162 e) ec99905_771_1_126 ec99905_771_1_100 (ec99905_771_1_217 e (ec99905_771_1_45 e) ec99905_771_1_110 (nat_lit 1000) (ec99905_771_1_214 e ec99905_771_1_20 (ec99905_771_1_45 e) (ec99905_771_1_189 e) (ec99905_771_1_210 e))) (ec99905_771_1_211 e ec99905_771_1_9 (ec99905_771_1_162 e) ec99905_771_1_77 (ec99905_771_1_264 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_771_1_25 e) ec99905_771_1_13 ((by decide +kernel))).2.2.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_162 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_147 e) ec99905_771_1_54) ec99905_771_1_122 ec99905_771_1_159 (ec99905_771_1_233 e (ec99905_771_1_162 e) ec99905_771_1_101 (nat_lit 65536) (ec99905_771_1_232 e ec99905_771_1_10 (ec99905_771_1_162 e) ec99905_771_1_104 (ec99905_771_1_266 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_771_1_231 e) (ec99905_771_1_147 e) ec99905_771_1_54 ec99905_771_1_120 ec99905_771_1_89 (ec99905_771_1_228 e ec99905_771_1_21 (ec99905_771_1_147 e) (ec99905_771_1_190 e) (ec99905_771_1_230 e)) (ec99905_771_1_237 e (nat_lit 1048576) (ec99905_771_1_275 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_771_1_147 e)).2.1 (ec99905_771_1_125 e))))) (ec99905_771_1_227 e))))) (ec99905_771_1_224 e ec99905_771_1_124 ec99905_771_1_176 Bool.true Bool.false (ec99905_771_1_223 e ec99905_771_1_102 Bool.true (nat_lit 4294280100184062) (ec99905_771_1_222 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_771_1_24 (nat_lit 0) ec99905_771_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_771_1_215 e)) (ec99905_771_1_273 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_771_1_223 e ec99905_771_1_161 Bool.false (nat_lit 655359) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_771_1_215 e) (ec99905_771_1_167 e) (ec99905_771_1_41 e) ec99905_771_1_118 ec99905_771_1_84 (ec99905_771_1_220 e ec99905_771_1_16 (ec99905_771_1_167 e) (ec99905_771_1_156 e) (ec99905_771_1_219 e)) (ec99905_771_1_218 e ec99905_771_1_3 (ec99905_771_1_41 e) ec99905_771_1_78 (ec99905_771_1_265 e)) (ec99905_771_1_281 e ec_h0))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ellScale_oai : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ :=
  ⟨e.large, e.valid.k_ge, by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE ec99905_771_1_24 (ec99905_771_1_1 e)) (ec99905_771_1_282 e ec_h0)))⟩

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_oai
