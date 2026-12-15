-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:39:40.605646+00:00
-- url     : https://prove2.me/submissions/594d8c9b-a489-4756-ba10-47c17806bab6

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
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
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
import Theorems.hex_1f.hex_e4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_c9.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_ce.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqComp
import Theorems.hex_56.hex_2f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_eqFlip
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
import Theorems.hex_d1.hex_c7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bScale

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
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

private theorem ec99905_1511_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_1511_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_12 e ec_h0).2

private theorem ec99905_1511_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_12 e ec_h0).1

private theorem ec99905_1511_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_17 e ec_h0).1

private theorem ec99905_1511_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_17 e ec_h0).2

private theorem ec99905_1511_1_22 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_8 e))) (ec99905_1511_1_8 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_1511_1_8 e)).2

private theorem ec99905_1511_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_21 e ec_h0).2

private theorem ec99905_1511_1_26 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_1511_1_39 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec99905_1511_1_36 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_1511_1_36) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_1511_1_36) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_1511_1_36

private theorem ec99905_1511_1_71 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LE.le Real Real.instLE (ec99905_1511_1_41 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99905_1511_1_41 e)

private theorem ec99905_1511_1_78 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_70 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_70 e)

private theorem ec99905_1511_1_79 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_1511_1_63 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_1511_1_63 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec99905_1511_1_63

private theorem ec99905_1511_1_84 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.n (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ @OAI.NumberTheory.Transcendence.Mobile.Config.Valid.n_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)

private theorem ec99905_1511_1_85 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_1511_1_70 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_70 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_70 e)

private theorem ec99905_1511_1_89 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_68 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_68 e)

private theorem ec99905_1511_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) c) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_72 e)

private theorem ec99905_1511_1_92 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) c) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_72 e)

private theorem ec99905_1511_1_94 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_72 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_72 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_72 e)

private theorem ec99905_1511_1_96 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec99905_1511_1_9 e) (ec99905_1511_1_32 e))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_9 e)) (ec99905_1511_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_1511_1_9 e) (ec99905_1511_1_32 e)

private theorem ec99905_1511_1_103 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_74 → @LT.lt Real Real.instLT ec99905_1511_1_74 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_74

private theorem ec99905_1511_1_104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_1511_1_68 e)

private theorem ec99905_1511_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LT.lt Real Real.instLT (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LE.le Real Real.instLE (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_42 e) → @LE.le Real Real.instLE (ec99905_1511_1_42 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_8 e) → @LE.le Real Real.instLE (ec99905_1511_1_8 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)

private theorem ec99905_1511_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_45 e) (ec99905_1511_1_32 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_32 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_45 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_1511_1_45 e) (ec99905_1511_1_32 e)).2.2.1

private theorem ec99905_1511_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1511_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_41 e) → @LE.le Real Real.instLE (ec99905_1511_1_41 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_71 e ec99905_1511_1_30 ((by decide +kernel))).2

private theorem ec99905_1511_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_156 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_156 e))) (ec99905_1511_1_156 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_1511_1_156 e)

private theorem ec99905_1511_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1511_1_41 e) ec99905_1511_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1511_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_41 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_158 e).2.1

private theorem ec99905_1511_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_156 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_168 e).1

private theorem ec99905_1511_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_70 e) → @LE.le Real Real.instLE (ec99905_1511_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_70 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_70 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_104 e (ec99905_1511_1_70 e)

private theorem ec99905_1511_1_183 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1511_1_179)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1511_1_179)) ec99905_1511_1_179) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_1511_1_179

private theorem ec99905_1511_1_185 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1511_1_179) :=
  ec99905_1511_1_183.1

private theorem ec99905_1511_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_190 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_1511_1_190 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_190 e)

private theorem ec99905_1511_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_212 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_212 e)

private theorem ec99905_1511_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_204 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_204 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_204 e)

private theorem ec99905_1511_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_202 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_202 e))) (ec99905_1511_1_202 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_1511_1_202 e)

private theorem ec99905_1511_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_210 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_210 e))) (ec99905_1511_1_210 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec99905_1511_1_210 e)

private theorem ec99905_1511_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_1511_1_212 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_212 e)

private theorem ec99905_1511_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_210 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_222 e).1

private theorem ec99905_1511_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1511_1_202 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_221 e).1

private theorem ec99905_1511_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1511_1_210 e))) (ec99905_1511_1_210 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1511_1_222 e).2

private theorem ec99905_1511_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec99905_1511_1_184 e) (ec99905_1511_1_32 e))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_184 e)) (ec99905_1511_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_1511_1_184 e) (ec99905_1511_1_32 e)

private theorem ec99905_1511_1_274 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_74 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_1511_1_74 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_1511_1_74 ec99905_1511_1_40 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_1511_1_36))

private theorem ec99905_1511_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LT.lt Real Real.instLT (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_68 e) → @LE.le Real Real.instLE (ec99905_1511_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_239 e) → @LE.le Real Real.instLE (ec99905_1511_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_239 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_239 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_104 e (ec99905_1511_1_239 e)

private theorem ec99905_1511_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec99905_1511_1_292 e)) (ec99905_1511_1_292 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_292 e)

private theorem ec99905_1511_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_310 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_310 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_310 e)

private theorem ec99905_1511_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) ec99905_1511_1_48 (ec99905_1511_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e)

private theorem ec99905_1511_1_332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

private theorem ec99905_1511_1_333 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_33 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

private theorem ec99905_1511_1_334 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 ec99905_1511_1_33 ec99905_1511_1_300 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300

private theorem ec99905_1511_1_338 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99905_1511_1_331

private theorem ec99905_1511_1_341 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1511_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99905_1511_1_331

private theorem ec99905_1511_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_41 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_182 (ec99905_1511_1_41 e) ec99905_1511_1_185 (ec99905_1511_1_18 e ec_h0)

private theorem ec99905_1511_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_1511_1_368 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_368 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_368 e)

private theorem ec99905_1511_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_368 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_368 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_1511_1_368 e)

private theorem ec99905_1511_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_204 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_212 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_204 e) (ec99905_1511_1_212 e) (ec99905_1511_1_96 e)

private theorem ec99905_1511_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_220 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_1511_1_220 e) (ec99905_1511_1_42 e) (ec99905_1511_1_20 e ec_h0) (ec99905_1511_1_226 e)

private theorem ec99905_1511_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_56 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_56 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) ec99905_1511_1_56 (ec99905_1511_1_385 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e)

private theorem ec99905_1511_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1511_1_396 e)

private theorem ec99905_1511_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_68 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_103 (ec99905_1511_1_68 e) ec99905_1511_1_274 (ec99905_1511_1_39 (ec99905_1511_1_32 e) (ec99905_1511_1_23 e ec_h0).1).1

private theorem ec99905_1511_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec99905_1511_1_184 e) (ec99905_1511_1_355 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_184 e)) (@Nat.cast Real Real.instNatCast (ec99905_1511_1_355 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_1511_1_184 e) (ec99905_1511_1_355 e)

private theorem ec99905_1511_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @Eq Real (ec99905_1511_1_425 e) y → @Eq Real y (ec99905_1511_1_425 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_425 e)

private theorem ec99905_1511_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_1511_1_302 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_309 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_1511_1_302 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_1511_1_309 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_302 e) → @LE.le Real Real.instLE (ec99905_1511_1_302 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1511_1_309 e) → @LE.le Real Real.instLE (ec99905_1511_1_309 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_309 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_302 e) (ec99905_1511_1_309 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_309 e)))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_1511_1_302 e) (ec99905_1511_1_309 e)).2.2.2.2.2.2

private theorem ec99905_1511_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y z : Real), @Eq Real (ec99905_1511_1_425 e) y → @Eq Real y z → @Eq Real (ec99905_1511_1_425 e) z :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec99905_1511_1_425 e)

private theorem ec99905_1511_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_118 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_220 e) (ec99905_1511_1_42 e) (ec99905_1511_1_226 e) (ec99905_1511_1_20 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (ec99905_1511_1_8 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec99905_1511_1_21 e ec_h0).1)

private theorem ec99905_1511_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_76 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_76 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_76 (ec99905_1511_1_440 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)

private theorem ec99905_1511_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_464 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_464 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1511_1_464 e)

private theorem ec99905_1511_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_42 e) (ec99905_1511_1_8 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1511_1_8 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_118 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_1511_1_446 e ec_h0)

private theorem ec99905_1511_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_91 (ec99905_1511_1_482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e)

private theorem ec99905_1511_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) ec99905_1511_1_34 (ec99905_1511_1_180 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_330 e ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e) (ec99905_1511_1_328 e)

private theorem ec99905_1511_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1511_1_487 e)

private theorem ec99905_1511_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_487 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_487 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1511_1_487 e)

private theorem ec99905_1511_1_498 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 ec99905_1511_1_15 ec99905_1511_1_116 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116 ec99905_1511_1_334

private theorem ec99905_1511_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) ec99905_1511_1_13 (ec99905_1511_1_110 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_330 e ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e) (ec99905_1511_1_493 e)

private theorem ec99905_1511_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) ec99905_1511_1_29 (ec99905_1511_1_312 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_394 e ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e) (ec99905_1511_1_398 e)

private theorem ec99905_1511_1_520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_145 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_145 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_145 (ec99905_1511_1_514 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)

private theorem ec99905_1511_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1511_1_523 e)

private theorem ec99905_1511_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) ec99905_1511_1_40) (ec99905_1511_1_378 e)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_212 e) (ec99905_1511_1_378 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_212 e) ec99905_1511_1_40 (ec99905_1511_1_378 e) (ec99905_1511_1_378 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_378 e))

private theorem ec99905_1511_1_546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_47 ec99905_1511_1_370 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_462 e ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370 (ec99905_1511_1_466 e)

private theorem ec99905_1511_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) ec99905_1511_1_0 ec99905_1511_1_120 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_394 e ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120 (ec99905_1511_1_518 e)

private theorem ec99905_1511_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_70 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_241 e) (ec99905_1511_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_202 e) (ec99905_1511_1_241 e) ((ec99905_1511_1_71 e ec99905_1511_1_25 ((by decide +kernel))).2.1 (ec99905_1511_1_369 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_1511_1_241 e) (ec99905_1511_1_202 e) (ec99905_1511_1_221 e).2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_1511_1_217 e) (ec99905_1511_1_45 e) (ec99905_1511_1_84 e) (ec99905_1511_1_227 e))

private theorem ec99905_1511_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_54 (ec99905_1511_1_453 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_490 e ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e) (ec99905_1511_1_489 e)

private theorem ec99905_1511_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_1511_1_68 e) (ec99905_1511_1_70 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1511_1_171 e).1 (ec99905_1511_1_402 e ec_h0) (ec99905_1511_1_549 e ec_h0)

private theorem ec99905_1511_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_31 ec99905_1511_1_223 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_462 e ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223 (ec99905_1511_1_546 e)

private theorem ec99905_1511_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_257 (ec99905_1511_1_566 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2417851565442282056540487680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2417851565442282056540487680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2417851565442282056540487680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_257 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)

private theorem ec99905_1511_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1511_1_571 e)

private theorem ec99905_1511_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (ec99905_1511_1_107 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_573 e (ec99905_1511_1_107 e)

private theorem ec99905_1511_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) ec99905_1511_1_16 ec99905_1511_1_123 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_462 e ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123 (ec99905_1511_1_561 e)

private theorem ec99905_1511_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_27 (ec99905_1511_1_390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_490 e ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e) (ec99905_1511_1_555 e)

private theorem ec99905_1511_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_130 (ec99905_1511_1_510 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e) (ec99905_1511_1_524 e)

private theorem ec99905_1511_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) ec99905_1511_1_40 ec99905_1511_1_264 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_1511_1_40) (Nat.mul n ec99905_1511_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_576 e ec99905_1511_1_40 ec99905_1511_1_264

private theorem ec99905_1511_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e)) ec99905_1511_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_76 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_465 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_1511_1_585 e)

private theorem ec99905_1511_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_249 (ec99905_1511_1_592 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)

private theorem ec99905_1511_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_1511_1_594 e)

private theorem ec99905_1511_1_605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) ec99905_1511_1_7 (ec99905_1511_1_261 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_490 e ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e) (ec99905_1511_1_586 e)

private theorem ec99905_1511_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_115 (ec99905_1511_1_488 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e) (ec99905_1511_1_587 e)

private theorem ec99905_1511_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_93 (ec99905_1511_1_435 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e) (ec99905_1511_1_607 e)

private theorem ec99905_1511_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_57 (ec99905_1511_1_380 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e) (ec99905_1511_1_608 e)

private theorem ec99905_1511_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_247 (ec99905_1511_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e) (ec99905_1511_1_568 e)

private theorem ec99905_1511_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_28 (ec99905_1511_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e) (ec99905_1511_1_609 e)

private theorem ec99905_1511_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_1511_1_212 e) (ec99905_1511_1_368 e) (ec99905_1511_1_383 e) (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_259 e (ec99905_1511_1_368 e)) (ec99905_1511_1_426 e) (ec99905_1511_1_459 e) (ec99905_1511_1_224 e (ec99905_1511_1_368 e) (ec99905_1511_1_292 e) (ec99905_1511_1_399 e) (ec99905_1511_1_459 e) (ec99905_1511_1_218 e) (ec99905_1511_1_376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_368 e) (ec99905_1511_1_292 e) ec99905_1511_1_40 (ec99905_1511_1_292 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_292 e)))) (ec99905_1511_1_375 e (ec99905_1511_1_212 e) (ec99905_1511_1_399 e) (ec99905_1511_1_292 e) (ec99905_1511_1_459 e) (ec99905_1511_1_376 e) (ec99905_1511_1_218 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_368 e) ec99905_1511_1_40 (ec99905_1511_1_292 e) (ec99905_1511_1_292 e) (ec99905_1511_1_301 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_438 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_1511_1_293 e) (ec99905_1511_1_38 e))

private theorem ec99905_1511_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_1511_1_368 e) (ec99905_1511_1_204 e) (ec99905_1511_1_212 e) (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_389 e (ec99905_1511_1_204 e)) (ec99905_1511_1_425 e) (ec99905_1511_1_460 e) (ec99905_1511_1_375 e (ec99905_1511_1_204 e) (ec99905_1511_1_399 e) (ec99905_1511_1_290 e) (ec99905_1511_1_460 e) (ec99905_1511_1_376 e) (ec99905_1511_1_219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_204 e) (ec99905_1511_1_399 e) ec99905_1511_1_40 (ec99905_1511_1_399 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_399 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_204 e) (ec99905_1511_1_368 e) (ec99905_1511_1_290 e) (ec99905_1511_1_399 e) (ec99905_1511_1_460 e) (ec99905_1511_1_219 e) (ec99905_1511_1_376 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_204 e) ec99905_1511_1_40 (ec99905_1511_1_399 e) (ec99905_1511_1_399 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_399 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_426 e)) (ec99905_1511_1_96 e)

private theorem ec99905_1511_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) ec99905_1511_1_1 (ec99905_1511_1_98 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_522 e ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e) (ec99905_1511_1_611 e)

private theorem ec99905_1511_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e)) ec99905_1511_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_145 ec99905_1511_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_521 e ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e) (ec99905_1511_1_611 e)

private theorem ec99905_1511_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_237 (ec99905_1511_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e) (ec99905_1511_1_595 e)

private theorem ec99905_1511_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_236 (ec99905_1511_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e) (ec99905_1511_1_610 e)

private theorem ec99905_1511_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_1511_1_302 e) (ec99905_1511_1_310 e) (ec99905_1511_1_309 e) (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_339 e (ec99905_1511_1_310 e)) (ec99905_1511_1_438 e) (ec99905_1511_1_467 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_302 e) (ec99905_1511_1_310 e) (ec99905_1511_1_364 e) (ec99905_1511_1_378 e) (ec99905_1511_1_467 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_72 e) (ec99905_1511_1_212 e) (ec99905_1511_1_186 e) (ec99905_1511_1_292 e) (ec99905_1511_1_364 e) (ec99905_1511_1_94 e) (ec99905_1511_1_218 e) (ec99905_1511_1_92 e ec99905_1511_1_40 (ec99905_1511_1_292 e) (ec99905_1511_1_292 e) (ec99905_1511_1_301 e))) (ec99905_1511_1_315 e) (ec99905_1511_1_92 e (ec99905_1511_1_292 e) (ec99905_1511_1_378 e) (ec99905_1511_1_430 e) (ec99905_1511_1_532 e))) (ec99905_1511_1_224 e (ec99905_1511_1_383 e) (ec99905_1511_1_292 e) (ec99905_1511_1_404 e) (ec99905_1511_1_467 e) (ec99905_1511_1_218 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_310 e) (ec99905_1511_1_72 e) (ec99905_1511_1_378 e) (ec99905_1511_1_186 e) (ec99905_1511_1_404 e) (ec99905_1511_1_315 e) (ec99905_1511_1_94 e) (ec99905_1511_1_90 e (ec99905_1511_1_378 e) ec99905_1511_1_40 (ec99905_1511_1_378 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_1511_1_378 e)))) (ec99905_1511_1_90 e (ec99905_1511_1_292 e) (ec99905_1511_1_378 e) (ec99905_1511_1_430 e) (ec99905_1511_1_532 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_437 e)) (ec99905_1511_1_242 e)

private theorem ec99905_1511_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e) (ec99905_1511_1_616 e)

private theorem ec99905_1511_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_203 (ec99905_1511_1_581 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e) (ec99905_1511_1_616 e)

private theorem ec99905_1511_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_211 (ec99905_1511_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e) (ec99905_1511_1_617 e)

private theorem ec99905_1511_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_196 (ec99905_1511_1_553 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e) (ec99905_1511_1_621 e)

private theorem ec99905_1511_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_191 (ec99905_1511_1_565 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e) (ec99905_1511_1_620 e)

private theorem ec99905_1511_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_175 (ec99905_1511_1_544 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e) (ec99905_1511_1_622 e)

private theorem ec99905_1511_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_178 (ec99905_1511_1_564 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e) (ec99905_1511_1_623 e)

private theorem ec99905_1511_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_166 (ec99905_1511_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e) (ec99905_1511_1_624 e)

private theorem ec99905_1511_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (ec99905_1511_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 ec99905_1511_1_152) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e) (ec99905_1511_1_626 e)

private theorem ec99905_1511_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_152 (ec99905_1511_1_513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e) (ec99905_1511_1_626 e)

private theorem ec99905_1511_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_167) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e) (ec99905_1511_1_625 e)

private theorem ec99905_1511_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_167 (ec99905_1511_1_559 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e) (ec99905_1511_1_625 e)

private theorem ec99905_1511_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_132 (ec99905_1511_1_502 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e) (ec99905_1511_1_628 e)

private theorem ec99905_1511_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_112 (ec99905_1511_1_478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e) (ec99905_1511_1_631 e)

private theorem ec99905_1511_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_143 (ec99905_1511_1_554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e) (ec99905_1511_1_630 e)

private theorem ec99905_1511_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (ec99905_1511_1_107 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 ec99905_1511_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e) (ec99905_1511_1_632 e)

private theorem ec99905_1511_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_80 (ec99905_1511_1_431 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e) (ec99905_1511_1_632 e)

private theorem ec99905_1511_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_138 (ec99905_1511_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e) (ec99905_1511_1_633 e)

private theorem ec99905_1511_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_51 (ec99905_1511_1_353 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e) (ec99905_1511_1_635 e)

private theorem ec99905_1511_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_37 (ec99905_1511_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e) (ec99905_1511_1_637 e)

private theorem ec99905_1511_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_213 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e) (ec99905_1511_1_636 e)

private theorem ec99905_1511_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_119 (ec99905_1511_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e) (ec99905_1511_1_636 e)

private theorem ec99905_1511_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_119) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_119 (ec99905_1511_1_213 e) (ec99905_1511_1_545 e) (ec99905_1511_1_636 e)

private theorem ec99905_1511_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_475) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_475 Bool.false (nat_lit 32767999) (ec99905_1511_1_574 e (ec99905_1511_1_243 e) (ec99905_1511_1_64 e) ec99905_1511_1_329 ec99905_1511_1_388 (ec99905_1511_1_570 e ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e) (ec99905_1511_1_628 e)) (ec99905_1511_1_569 e ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e) (ec99905_1511_1_568 e)) (ec99905_1511_1_391 e ec_h0))

private theorem ec99905_1511_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_35 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_257 ec99905_1511_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_570 e ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108 (ec99905_1511_1_638 e)

private theorem ec99905_1511_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (ec99905_1511_1_35 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 ec99905_1511_1_5) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108 (ec99905_1511_1_638 e)

private theorem ec99905_1511_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) ec99905_1511_1_5 ec99905_1511_1_108 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_567 e ec99905_1511_1_5 (ec99905_1511_1_35 e) ec99905_1511_1_108 (ec99905_1511_1_638 e)

private theorem ec99905_1511_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_484 ec99905_1511_1_452) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_484 ec99905_1511_1_452 Bool.false Bool.false (ec99905_1511_1_578 e ec99905_1511_1_481 Bool.false (nat_lit 65535) (ec99905_1511_1_572 e (ec99905_1511_1_105 e) (ec99905_1511_1_233 e) ec99905_1511_1_384 ec99905_1511_1_362 (ec99905_1511_1_579 e (ec99905_1511_1_65 e) ec99905_1511_1_371 (nat_lit 1000) (ec99905_1511_1_570 e ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e) (ec99905_1511_1_617 e))) (ec99905_1511_1_569 e ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e) (ec99905_1511_1_621 e)) (ec99905_1511_1_169 e)))

private theorem ec99905_1511_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_1511_1_193) (Nat.mul (nat_lit 2) ec99905_1511_1_285) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_576 e ec99905_1511_1_193 ec99905_1511_1_285 (nat_lit 2) (ec99905_1511_1_569 e ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e) (ec99905_1511_1_637 e))

private theorem ec99905_1511_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1511_1_193)) (Nat.mul (nat_lit 100) ec99905_1511_1_287) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_579 e ec99905_1511_1_193 ec99905_1511_1_287 (nat_lit 100) (ec99905_1511_1_570 e ec99905_1511_1_37 ec99905_1511_1_193 (ec99905_1511_1_199 e) (ec99905_1511_1_637 e))

private theorem ec99905_1511_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_479 ec99905_1511_1_403) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_479 ec99905_1511_1_403 Bool.false Bool.false (ec99905_1511_1_599 e ec99905_1511_1_476 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1511_1_594 e) (ec99905_1511_1_156 e) (ec99905_1511_1_181 e) ec99905_1511_1_366 ec99905_1511_1_358 (ec99905_1511_1_597 e ec99905_1511_1_203 (ec99905_1511_1_156 e) (ec99905_1511_1_581 e) (ec99905_1511_1_616 e)) (ec99905_1511_1_596 e ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e) (ec99905_1511_1_620 e)) (ec99905_1511_1_168 e).2))

private theorem ec99905_1511_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_351 ec99905_1511_1_411) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_525 e ec99905_1511_1_351 ec99905_1511_1_411 Bool.true Bool.true (ec99905_1511_1_528 e ec99905_1511_1_206 ec99905_1511_1_59 ec99905_1511_1_232 ec99905_1511_1_187 (ec99905_1511_1_531 e ec99905_1511_1_193 ec99905_1511_1_215 (nat_lit 100) (ec99905_1511_1_520 e ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e) (ec99905_1511_1_608 e))) (ec99905_1511_1_527 e ec99905_1511_1_40 ec99905_1511_1_176 (nat_lit 70) (ec99905_1511_1_615 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec99905_1511_1_525 e ec99905_1511_1_225 ec99905_1511_1_359 Bool.true Bool.false (ec99905_1511_1_529 e ec99905_1511_1_188 Bool.true (nat_lit 1844674407370955161529) (ec99905_1511_1_528 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (nat_lit 0) ec99905_1511_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_1511_1_523 e)) (ec99905_1511_1_615 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99905_1511_1_529 e ec99905_1511_1_349 Bool.false (nat_lit 99) (ec99905_1511_1_530 e (ec99905_1511_1_210 e) (ec99905_1511_1_243 e) ec99905_1511_1_230 ec99905_1511_1_194 (ec99905_1511_1_520 e ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e) (ec99905_1511_1_607 e)) (ec99905_1511_1_521 e ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e) (ec99905_1511_1_609 e)) (ec99905_1511_1_228 e))))

private theorem ec99905_1511_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_1511_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_257 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_570 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851565442282056540487680)) (ec99905_1511_1_645 e)

private theorem ec99905_1511_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) ec99905_1511_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_257 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_569 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2417851565442282056540487680)) (ec99905_1511_1_645 e)

private theorem ec99905_1511_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) ec99905_1511_1_59 ec99905_1511_1_279 → @LT.lt Real Real.instLT ec99905_1511_1_206 ec99905_1511_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_298 ec99905_1511_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e ec99905_1511_1_206 ec99905_1511_1_59 ec99905_1511_1_298 ec99905_1511_1_279 (ec99905_1511_1_648 e)

private theorem ec99905_1511_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_308 e) ec99905_1511_1_340 → @LE.le Real Real.instLE (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_303 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_602 e (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) ec99905_1511_1_303 ec99905_1511_1_340 (ec99905_1511_1_639 e)

private theorem ec99905_1511_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_477 ec99905_1511_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_477 ec99905_1511_1_539 Bool.false Bool.false (ec99905_1511_1_642 e ec_h0)

private theorem ec99905_1511_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_82 (ec99905_1511_1_537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e) (ec99905_1511_1_640 e)

private theorem ec99905_1511_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_240 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e) (ec99905_1511_1_640 e)

private theorem ec99905_1511_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_240 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_82 (ec99905_1511_1_240 e) (ec99905_1511_1_537 e) (ec99905_1511_1_640 e)

private theorem ec99905_1511_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1511_1_270 (ec99905_1511_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec99905_1511_1_76 (ec99905_1511_1_440 e) (Nat.add ec99905_1511_1_372 ec99905_1511_1_365) ec99905_1511_1_270 (ec99905_1511_1_233 e) (Nat.add ec99905_1511_1_133 ec99905_1511_1_162) (ec99905_1511_1_101 ec99905_1511_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_1511_1_464 e) ec99905_1511_1_58 ec99905_1511_1_207 ec99905_1511_1_133 ec99905_1511_1_162 (ec99905_1511_1_465 e ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123 (ec99905_1511_1_561 e)) (ec99905_1511_1_468 e ec99905_1511_1_193 ec99905_1511_1_150 (nat_lit 64) (ec99905_1511_1_465 e ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223 (ec99905_1511_1_546 e)))) (ec99905_1511_1_463 e ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370 (ec99905_1511_1_466 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_1511_1_471 e ec99905_1511_1_372 ec99905_1511_1_365 Bool.true Bool.true (ec99905_1511_1_471 e ec99905_1511_1_173 ec99905_1511_1_282 Bool.false Bool.true (ec99905_1511_1_469 e ec99905_1511_1_151 Bool.false (nat_lit 9) (ec99905_1511_1_470 e ec99905_1511_1_58 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_136 (nat_lit 0) (ec99905_1511_1_463 e ec99905_1511_1_16 ec99905_1511_1_58 ec99905_1511_1_123 (ec99905_1511_1_561 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99905_1511_1_464 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec99905_1511_1_58 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec99905_1511_1_469 e ec99905_1511_1_268 Bool.true (nat_lit 63) (ec99905_1511_1_473 e ec99905_1511_1_209 ec99905_1511_1_67 ec99905_1511_1_159 ec99905_1511_1_128 (ec99905_1511_1_472 e ec99905_1511_1_193 ec99905_1511_1_149 (nat_lit 10) (ec99905_1511_1_463 e ec99905_1511_1_31 ec99905_1511_1_193 ec99905_1511_1_223 (ec99905_1511_1_546 e))) (ec99905_1511_1_468 e ec99905_1511_1_40 ec99905_1511_1_122 (nat_lit 7) (ec99905_1511_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99905_1511_1_33 ec99905_1511_1_300 (Nat.add ec99905_1511_1_124 ec99905_1511_1_86) ec99905_1511_1_209 ec99905_1511_1_67 (Nat.mul (nat_lit 10) ec99905_1511_1_95) (Nat.mul (nat_lit 7) ec99905_1511_1_49) (ec99905_1511_1_338 ec99905_1511_1_193 ec99905_1511_1_95 (nat_lit 10) (ec99905_1511_1_332 ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116 ec99905_1511_1_334)) (ec99905_1511_1_341 ec99905_1511_1_40 ec99905_1511_1_49 (nat_lit 7) (ec99905_1511_1_333 (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1511_1_498)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99905_1511_1_331 ec99905_1511_1_206 ec99905_1511_1_59 ec99905_1511_1_124 ec99905_1511_1_86 (ec99905_1511_1_341 ec99905_1511_1_193 ec99905_1511_1_88 (nat_lit 100) (ec99905_1511_1_333 ec99905_1511_1_15 ec99905_1511_1_193 ec99905_1511_1_116 ec99905_1511_1_334)) (ec99905_1511_1_338 ec99905_1511_1_40 ec99905_1511_1_53 (nat_lit 70) (ec99905_1511_1_332 (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1511_1_498)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec99905_1511_1_471 e ec99905_1511_1_283 ec99905_1511_1_157 Bool.false Bool.true (ec99905_1511_1_469 e ec99905_1511_1_265 Bool.false (nat_lit 9) (ec99905_1511_1_470 e ec99905_1511_1_66 (ec99905_1511_1_233 e) ec99905_1511_1_139 ec99905_1511_1_163 (ec99905_1511_1_472 e ec99905_1511_1_40 ec99905_1511_1_113 (nat_lit 100000) (ec99905_1511_1_463 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_1511_1_585 e))) (ec99905_1511_1_465 e ec99905_1511_1_47 (ec99905_1511_1_233 e) ec99905_1511_1_370 (ec99905_1511_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec99905_1511_1_56 (ec99905_1511_1_385 e) (Nat.add ec99905_1511_1_251 ec99905_1511_1_248) ec99905_1511_1_66 (ec99905_1511_1_233 e) (Nat.mul (nat_lit 100000) ec99905_1511_1_83) (ec99905_1511_1_62 ec99905_1511_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_1511_1_396 e) ec99905_1511_1_40 ec99905_1511_1_83 (nat_lit 100000) (ec99905_1511_1_397 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_1511_1_547 e))) (ec99905_1511_1_393 e ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120 (ec99905_1511_1_518 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1511_1_396 e) ec99905_1511_1_251 ec99905_1511_1_248 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_1511_1_396 e) ec99905_1511_1_238 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1511_1_396 e) ec99905_1511_1_63 (ec99905_1511_1_65 e) ec99905_1511_1_111 ec99905_1511_1_135 (ec99905_1511_1_400 e ec99905_1511_1_40 ec99905_1511_1_77 (nat_lit 100) (ec99905_1511_1_393 e (nat_lit 1) ec99905_1511_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_1511_1_547 e))) (ec99905_1511_1_397 e ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e) (ec99905_1511_1_398 e)) (ec99905_1511_1_79 ec99905_1511_1_200 (ec99905_1511_1_65 e) (ec99905_1511_1_79 ec99905_1511_1_179 ec99905_1511_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_1511_1_179 ec99905_1511_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_1511_1_179 ec99905_1511_1_40 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec99905_1511_1_200 ec99905_1511_1_179 ec99905_1511_1_183.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_1511_1_182 (ec99905_1511_1_41 e) (ec99905_1511_1_18 e ec_h0) ec99905_1511_1_185)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_1511_1_396 e) (ec99905_1511_1_105 e) (ec99905_1511_1_233 e) ec99905_1511_1_144 ec99905_1511_1_114 (ec99905_1511_1_400 e (ec99905_1511_1_65 e) ec99905_1511_1_129 (nat_lit 1000) (ec99905_1511_1_393 e ec99905_1511_1_29 (ec99905_1511_1_65 e) (ec99905_1511_1_312 e) (ec99905_1511_1_398 e))) (ec99905_1511_1_397 e ec99905_1511_1_0 (ec99905_1511_1_233 e) ec99905_1511_1_120 (ec99905_1511_1_518 e)) (ec99905_1511_1_169 e)))))) (ec99905_1511_1_469 e ec99905_1511_1_134 Bool.true (nat_lit 999551) (ec99905_1511_1_473 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (nat_lit 0) ec99905_1511_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_1511_1_464 e)) (ec99905_1511_1_591 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec99905_1511_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) ec99905_1511_1_540 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_499 ec99905_1511_1_540) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_525 e ec99905_1511_1_499 ec99905_1511_1_540 Bool.true Bool.true (ec99905_1511_1_650 e)

private theorem ec99905_1511_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_1511_1_40) (Nat.mul (nat_lit 70) ec99905_1511_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_588 e (nat_lit 70) (ec99905_1511_1_652 e)

private theorem ec99905_1511_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_1511_1_40)) (Nat.mul (nat_lit 18446744073709551616) ec99905_1511_1_269) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_579 e ec99905_1511_1_40 ec99905_1511_1_269 (nat_lit 18446744073709551616) (ec99905_1511_1_651 e)

private theorem ec99905_1511_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_1511_1_40) (Nat.mul (nat_lit 1048576) ec99905_1511_1_264) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_588 e (nat_lit 1048576) (ec99905_1511_1_652 e)

private theorem ec99905_1511_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_210 e) ec99905_1511_1_73 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_210 e) ec99905_1511_1_73) (ec99905_1511_1_233 e) ec99905_1511_1_270 (ec99905_1511_1_26 (nat_lit 64) (ec99905_1511_1_210 e) ec99905_1511_1_40 ((ec99905_1511_1_158 e).1 (ec99905_1511_1_369 e ec_h0))) (ec99905_1511_1_659 e ec_h0)

private theorem ec99905_1511_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1511_1_73 (ec99905_1511_1_210 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_1511_1_210 e) ec99905_1511_1_73 (ec99905_1511_1_664 e ec_h0)

private theorem ec99905_1511_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add (nat_lit 0) ec99905_1511_1_264) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1511_1_40 (nat_lit 0) ec99905_1511_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_1511_1_571 e)) (ec99905_1511_1_652 e)

private theorem ec99905_1511_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add (nat_lit 0) ec99905_1511_1_264) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_666 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec99905_1511_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_213 e) ec99905_1511_1_304 → @Eq Real (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_294 ec99905_1511_1_304) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) ec99905_1511_1_294 ec99905_1511_1_304 (ec99905_1511_1_658 e)

private theorem ec99905_1511_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (ec99905_1511_1_210 e) ec99905_1511_1_342 → @LT.lt Real Real.instLT ec99905_1511_1_73 (ec99905_1511_1_210 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_272 ec99905_1511_1_342) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e ec99905_1511_1_73 (ec99905_1511_1_210 e) ec99905_1511_1_272 ec99905_1511_1_342 (ec99905_1511_1_662 e)

private theorem ec99905_1511_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_1511_1_318 e) (ec99905_1511_1_156 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_346 ec99905_1511_1_367) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_600 e (ec99905_1511_1_318 e) (ec99905_1511_1_156 e) ec99905_1511_1_346 ec99905_1511_1_367 (ec99905_1511_1_604 e (ec99905_1511_1_308 e) ec99905_1511_1_336 (nat_lit 4) (ec99905_1511_1_597 e ec99905_1511_1_167 (ec99905_1511_1_308 e) (ec99905_1511_1_559 e) (ec99905_1511_1_625 e))) (ec99905_1511_1_619 e)

private theorem ec99905_1511_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_8 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e) (ec99905_1511_1_656 e)

private theorem ec99905_1511_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_52 (ec99905_1511_1_535 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e) (ec99905_1511_1_656 e)

private theorem ec99905_1511_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_8 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_52 (ec99905_1511_1_8 e) (ec99905_1511_1_535 e) (ec99905_1511_1_656 e)

private theorem ec99905_1511_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_64 e) (ec99905_1511_1_35 e))) (Nat.add ec99905_1511_1_387 ec99905_1511_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_1511_1_571 e) (ec99905_1511_1_64 e) (ec99905_1511_1_35 e) ec99905_1511_1_387 ec99905_1511_1_273 (ec99905_1511_1_570 e ec99905_1511_1_247 (ec99905_1511_1_64 e) (ec99905_1511_1_563 e) (ec99905_1511_1_568 e)) (ec99905_1511_1_643 e)

private theorem ec99905_1511_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 604462891360570513596612607)) ec99905_1511_1_276) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_276 Bool.true (nat_lit 604462891360570513596612607) (ec99905_1511_1_667 e)

private theorem ec99905_1511_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_107 e) (ec99905_1511_1_65 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_306 ec99905_1511_1_374) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_574 e (ec99905_1511_1_107 e) (ec99905_1511_1_65 e) ec99905_1511_1_306 ec99905_1511_1_374 (ec99905_1511_1_570 e ec99905_1511_1_80 (ec99905_1511_1_107 e) (ec99905_1511_1_431 e) (ec99905_1511_1_632 e)) (ec99905_1511_1_569 e ec99905_1511_1_211 (ec99905_1511_1_65 e) (ec99905_1511_1_557 e) (ec99905_1511_1_617 e))

private theorem ec99905_1511_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_306 ec99905_1511_1_374) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_676 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_1511_1_68 e) (ec99905_1511_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_1511_1_32 e) (ec99905_1511_1_4 e) (ec99905_1511_1_23 e ec_h0).2) (ec99905_1511_1_402 e ec_h0))

private theorem ec99905_1511_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e))) (Nat.mul (nat_lit 2) ec99905_1511_1_288) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_604 e (ec99905_1511_1_8 e) ec99905_1511_1_288 (nat_lit 2) (ec99905_1511_1_671 e)

private theorem ec99905_1511_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_434 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e) (ec99905_1511_1_672 e)

private theorem ec99905_1511_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_434 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e) (ec99905_1511_1_672 e)

private theorem ec99905_1511_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_24 (ec99905_1511_1_504 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_24 (ec99905_1511_1_434 e) (ec99905_1511_1_504 e) (ec99905_1511_1_672 e)

private theorem ec99905_1511_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_409 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_289 ec99905_1511_1_409) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_289 ec99905_1511_1_409 Bool.true Bool.true (ec99905_1511_1_675 e)

private theorem ec99905_1511_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (ec99905_1511_1_174 e) ec99905_1511_1_382 → @Eq Real (ec99905_1511_1_174 e) (ec99905_1511_1_140 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_454 ec99905_1511_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_572 e (ec99905_1511_1_140 e) (ec99905_1511_1_174 e) ec99905_1511_1_454 ec99905_1511_1_382 (ec99905_1511_1_674 e)

private theorem ec99905_1511_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_1511_1_458) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_458 Bool.false (nat_lit 65535999) (ec99905_1511_1_677 e ec_h0)

private theorem ec99905_1511_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 ec99905_1511_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e) (ec99905_1511_1_681 e)

private theorem ec99905_1511_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) ec99905_1511_1_2 (ec99905_1511_1_337 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_593 e ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e) (ec99905_1511_1_681 e)

private theorem ec99905_1511_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 ec99905_1511_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e ec99905_1511_1_2 (ec99905_1511_1_423 e) (ec99905_1511_1_337 e) (ec99905_1511_1_681 e)

private theorem ec99905_1511_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_444 e) ec99905_1511_1_379 → @Eq Real (ec99905_1511_1_434 e) (ec99905_1511_1_444 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_275 ec99905_1511_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_434 e) (ec99905_1511_1_444 e) ec99905_1511_1_275 ec99905_1511_1_379 (ec99905_1511_1_679 e)

private theorem ec99905_1511_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_461 ec99905_1511_1_511) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_461 ec99905_1511_1_511 Bool.false Bool.false (ec99905_1511_1_684 e ec_h0)

private theorem ec99905_1511_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e) (ec99905_1511_1_244 e)) (Nat.add ec99905_1511_1_305 ec99905_1511_1_354) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_582 e (ec99905_1511_1_244 e) ec99905_1511_1_305 ec99905_1511_1_354 (ec99905_1511_1_634 e) (ec99905_1511_1_569 e ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e) (ec99905_1511_1_622 e))

private theorem ec99905_1511_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1511_1_249 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_596 e (nat_lit 1) (ec99905_1511_1_311 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112)) (ec99905_1511_1_686 e)

private theorem ec99905_1511_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_311 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1511_1_249 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_597 e (nat_lit 1) (ec99905_1511_1_311 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 112)) (ec99905_1511_1_686 e)

private theorem ec99905_1511_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_243 e) (ec99905_1511_1_210 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_335 ec99905_1511_1_322) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_572 e (ec99905_1511_1_210 e) (ec99905_1511_1_243 e) ec99905_1511_1_335 ec99905_1511_1_322 (ec99905_1511_1_570 e ec99905_1511_1_152 (ec99905_1511_1_210 e) (ec99905_1511_1_513 e) (ec99905_1511_1_626 e)) (ec99905_1511_1_569 e ec99905_1511_1_132 (ec99905_1511_1_243 e) (ec99905_1511_1_502 e) (ec99905_1511_1_628 e))

private theorem ec99905_1511_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_335 ec99905_1511_1_322) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_693 e (ec99905_1511_1_228 e)

private theorem ec99905_1511_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_434 e) ec99905_1511_1_278 → @Eq Real (ec99905_1511_1_423 e) (ec99905_1511_1_434 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_266 ec99905_1511_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_423 e) (ec99905_1511_1_434 e) ec99905_1511_1_266 ec99905_1511_1_278 (ec99905_1511_1_685 e)

private theorem ec99905_1511_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_244 e) (ec99905_1511_1_234 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_356 ec99905_1511_1_295) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_577 e (ec99905_1511_1_244 e) (ec99905_1511_1_234 e) ec99905_1511_1_356 ec99905_1511_1_295 (ec99905_1511_1_570 e ec99905_1511_1_175 (ec99905_1511_1_244 e) (ec99905_1511_1_544 e) (ec99905_1511_1_622 e)) (ec99905_1511_1_569 e ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e) (ec99905_1511_1_635 e))

private theorem ec99905_1511_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_197 ec99905_1511_1_229) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_528 e ec99905_1511_1_73 (ec99905_1511_1_210 e) ec99905_1511_1_197 ec99905_1511_1_229 (ec99905_1511_1_531 e ec99905_1511_1_40 ec99905_1511_1_177 (nat_lit 18446744073709551616) (ec99905_1511_1_520 e ec99905_1511_1_1 ec99905_1511_1_40 (ec99905_1511_1_98 e) (ec99905_1511_1_611 e))) (ec99905_1511_1_521 e ec99905_1511_1_93 (ec99905_1511_1_210 e) (ec99905_1511_1_435 e) (ec99905_1511_1_607 e)) (ec99905_1511_1_665 e ec_h0)

private theorem ec99905_1511_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_449) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_449 Bool.false (nat_lit 32767999) (ec99905_1511_1_694 e)

private theorem ec99905_1511_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_356 ec99905_1511_1_295) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_696 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_239 e) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec99905_1511_1_239 e) (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_240 e) (ec99905_1511_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_239 e) (ec99905_1511_1_240 e) (ec99905_1511_1_386 e))) (ec99905_1511_1_141 e)))

private theorem ec99905_1511_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_1511_1_347) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_529 e ec99905_1511_1_347 Bool.true (nat_lit 99) (ec99905_1511_1_697 e ec_h0)

private theorem ec99905_1511_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (ec99905_1511_1_319 e) ec99905_1511_1_323 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) (Nat.add ec99905_1511_1_255 ec99905_1511_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_601 e (ec99905_1511_1_311 e) (ec99905_1511_1_319 e) ec99905_1511_1_255 ec99905_1511_1_323 (ec99905_1511_1_691 e)

private theorem ec99905_1511_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) ec99905_1511_1_417 → @Eq Real (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_256 ec99905_1511_1_417) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) ec99905_1511_1_256 ec99905_1511_1_417 (ec99905_1511_1_692 e)

private theorem ec99905_1511_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_174 e) (ec99905_1511_1_140 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_454 ec99905_1511_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_683 e (ec99905_1511_1_569 e ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e) (ec99905_1511_1_610 e))

private theorem ec99905_1511_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) ec99905_1511_1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_523 e) (Nat.add ec99905_1511_1_360 ec99905_1511_1_410) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_525 e ec99905_1511_1_360 ec99905_1511_1_410 Bool.true Bool.false (ec99905_1511_1_700 e ec_h0)

private theorem ec99905_1511_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_454 ec99905_1511_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_703 e (ec99905_1511_1_480 e ec_h0)

private theorem ec99905_1511_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_106 e) (ec99905_1511_1_44 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_317 ec99905_1511_1_348) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_602 e (ec99905_1511_1_106 e) (ec99905_1511_1_44 e) ec99905_1511_1_317 ec99905_1511_1_348 (ec99905_1511_1_597 e ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e) (ec99905_1511_1_633 e)) (ec99905_1511_1_596 e ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e) (ec99905_1511_1_623 e))

private theorem ec99905_1511_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_317 ec99905_1511_1_348) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_706 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_1511_1_72 e) (ec99905_1511_1_19 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.cardJ e) (ec99905_1511_1_103 (ec99905_1511_1_72 e) ec99905_1511_1_274 (ec99905_1511_1_39 (ec99905_1511_1_38 e) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.Mobile.Layout.J e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finJ e) (OAI.NumberTheory.Transcendence.Mobile.Layout.nonemptyJ e))).1))

private theorem ec99905_1511_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_443) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_443 Bool.false (nat_lit 32767999) (ec99905_1511_1_699 e)

private theorem ec99905_1511_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_319 e) (ec99905_1511_1_308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_326 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_319 e) (ec99905_1511_1_308 e) ec99905_1511_1_326 ec99905_1511_1_340 (ec99905_1511_1_597 e ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e) (ec99905_1511_1_630 e)) (ec99905_1511_1_629 e)

private theorem ec99905_1511_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_326 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_709 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_1511_1_204 e) (ec99905_1511_1_32 e)).2.2.1

private theorem ec99905_1511_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_434 e) (ec99905_1511_1_444 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_275 ec99905_1511_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_688 e (ec99905_1511_1_596 e ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e) (ec99905_1511_1_595 e))

private theorem ec99905_1511_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_456 ec99905_1511_1_533) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_456 ec99905_1511_1_533 Bool.false Bool.false (ec99905_1511_1_698 e)

private theorem ec99905_1511_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_509) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_509 Bool.false (nat_lit 32767999) (ec99905_1511_1_705 e ec_h0)

private theorem ec99905_1511_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_448 Bool.false (nat_lit 1) (ec99905_1511_1_707 e)

private theorem ec99905_1511_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_447) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_447 Bool.false (nat_lit 1) (ec99905_1511_1_710 e)

private theorem ec99905_1511_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_320 e) ec99905_1511_1_216) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_573 e (ec99905_1511_1_320 e) ec99905_1511_1_216 ec99905_1511_1_344 ec99905_1511_1_296 (ec99905_1511_1_569 e ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e) (ec99905_1511_1_624 e)) (ec99905_1511_1_647 e)

private theorem ec99905_1511_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_107 e) (ec99905_1511_1_100 e)) (Nat.add ec99905_1511_1_305 ec99905_1511_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_582 e (ec99905_1511_1_100 e) ec99905_1511_1_305 ec99905_1511_1_314 (ec99905_1511_1_634 e) (ec99905_1511_1_569 e ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e) (ec99905_1511_1_631 e))

private theorem ec99905_1511_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_457 ec99905_1511_1_503) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_457 ec99905_1511_1_503 Bool.false Bool.false (ec99905_1511_1_714 e)

private theorem ec99905_1511_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_455 ec99905_1511_1_451) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_455 ec99905_1511_1_451 Bool.false Bool.false (ec99905_1511_1_715 e)

private theorem ec99905_1511_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_303 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_654 e (ec99905_1511_1_629 e)

private theorem ec99905_1511_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 112) ec99905_1511_1_249 (Nat.add (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec99905_1511_1_288) ec99905_1511_1_367)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) s → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) ec99905_1511_1_367 (Nat.mul (nat_lit 2) ec99905_1511_1_288) (ec99905_1511_1_619 e) (ec99905_1511_1_678 e)

private theorem ec99905_1511_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 112) ec99905_1511_1_249 (Nat.add (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec99905_1511_1_288) ec99905_1511_1_367)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) s → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_721 e (nat_lit 0)

private theorem ec99905_1511_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) s → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_722 e ((by decide +kernel))

private theorem ec99905_1511_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 112) ec99905_1511_1_249 (ec99905_1511_1_592 e)) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) Bool.true → @LE.le Real Real.instLE (ec99905_1511_1_156 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_1511_1_8 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_723 e Bool.true

private theorem ec99905_1511_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_1511_1_73 (ec99905_1511_1_210 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_272 ec99905_1511_1_342) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_669 e (ec99905_1511_1_627 e)

private theorem ec99905_1511_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_571 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_210 e) ec99905_1511_1_60) (Nat.add ec99905_1511_1_342 ec99905_1511_1_277) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_573 e (ec99905_1511_1_210 e) ec99905_1511_1_60 ec99905_1511_1_342 ec99905_1511_1_277 (ec99905_1511_1_627 e) (ec99905_1511_1_663 e)

private theorem ec99905_1511_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_44 e) (ec99905_1511_1_8 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_343 ec99905_1511_1_284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_44 e) (ec99905_1511_1_8 e) ec99905_1511_1_343 ec99905_1511_1_284 (ec99905_1511_1_597 e ec99905_1511_1_178 (ec99905_1511_1_44 e) (ec99905_1511_1_564 e) (ec99905_1511_1_623 e)) (ec99905_1511_1_673 e)

private theorem ec99905_1511_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_343 ec99905_1511_1_284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_727 e (ec99905_1511_1_22 e)

private theorem ec99905_1511_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_1511_1_100 e) (ec99905_1511_1_35 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_316 ec99905_1511_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_574 e (ec99905_1511_1_100 e) (ec99905_1511_1_35 e) ec99905_1511_1_316 ec99905_1511_1_271 (ec99905_1511_1_570 e ec99905_1511_1_112 (ec99905_1511_1_100 e) (ec99905_1511_1_478 e) (ec99905_1511_1_631 e)) (ec99905_1511_1_644 e)

private theorem ec99905_1511_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_1511_1_174 e)) (ec99905_1511_1_260 ec99905_1511_1_236) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (Nat.add (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Nat.mul (Nat.succ n) (Nat.add (ec99905_1511_1_260 ec99905_1511_1_236) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296) (ec99905_1511_1_260 ec99905_1511_1_236) (ec99905_1511_1_716 e)

private theorem ec99905_1511_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_1511_1_181 e) (ec99905_1511_1_423 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_357 ec99905_1511_1_267) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_600 e (ec99905_1511_1_181 e) (ec99905_1511_1_423 e) ec99905_1511_1_357 ec99905_1511_1_267 (ec99905_1511_1_597 e ec99905_1511_1_191 (ec99905_1511_1_181 e) (ec99905_1511_1_565 e) (ec99905_1511_1_620 e)) (ec99905_1511_1_687 e)

private theorem ec99905_1511_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_433) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_433 Bool.false (nat_lit 1) (ec99905_1511_1_728 e)

private theorem ec99905_1511_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_515 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_441 ec99905_1511_1_515) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_441 ec99905_1511_1_515 Bool.false Bool.false (ec99905_1511_1_732 e)

private theorem ec99905_1511_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_316 ec99905_1511_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_729 e (ec99905_1511_1_26 (nat_lit 0) (ec99905_1511_1_70 e) (ec99905_1511_1_8 e) (ec99905_1511_1_549 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99905_1511_1_48 (ec99905_1511_1_281 e) (Nat.add ec99905_1511_1_192 ec99905_1511_1_214) (ec99905_1511_1_70 e) (ec99905_1511_1_8 e) (ec99905_1511_1_61 ec99905_1511_1_34) (ec99905_1511_1_69 ec99905_1511_1_13) (ec99905_1511_1_324 e ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e) (ec99905_1511_1_328 e)) (ec99905_1511_1_327 e ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e) (ec99905_1511_1_493 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_1511_1_321 e) ec99905_1511_1_192 ec99905_1511_1_214 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_1511_1_321 e) (ec99905_1511_1_44 e) (ec99905_1511_1_8 e) ec99905_1511_1_87 ec99905_1511_1_117 (ec99905_1511_1_327 e (nat_lit 1) (ec99905_1511_1_44 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1511_1_516 e)) (ec99905_1511_1_324 e ec99905_1511_1_13 (ec99905_1511_1_8 e) (ec99905_1511_1_110 e) (ec99905_1511_1_493 e)) (ec99905_1511_1_22 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1511_1_321 e) (ec99905_1511_1_70 e) (ec99905_1511_1_44 e) ec99905_1511_1_131 ec99905_1511_1_81 (ec99905_1511_1_327 e ec99905_1511_1_34 (ec99905_1511_1_70 e) (ec99905_1511_1_180 e) (ec99905_1511_1_328 e)) (ec99905_1511_1_324 e (nat_lit 1) (ec99905_1511_1_44 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1511_1_516 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99905_1511_1_45 e) (ec99905_1511_1_19 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.n_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_217 e) (ec99905_1511_1_45 e) (ec99905_1511_1_227 e) (ec99905_1511_1_84 e)))))))

private theorem ec99905_1511_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_320 e) (ec99905_1511_1_109 e (ec99905_1511_1_244 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_350 ec99905_1511_1_450) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_577 e (ec99905_1511_1_320 e) (ec99905_1511_1_109 e (ec99905_1511_1_244 e)) ec99905_1511_1_350 ec99905_1511_1_450 (ec99905_1511_1_570 e ec99905_1511_1_166 (ec99905_1511_1_320 e) (ec99905_1511_1_534 e) (ec99905_1511_1_624 e)) (ec99905_1511_1_690 e)

private theorem ec99905_1511_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) (Nat.add ec99905_1511_1_313 ec99905_1511_1_297) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_601 e (ec99905_1511_1_106 e) (ec99905_1511_1_240 e) ec99905_1511_1_313 ec99905_1511_1_297 (ec99905_1511_1_596 e ec99905_1511_1_138 (ec99905_1511_1_106 e) (ec99905_1511_1_551 e) (ec99905_1511_1_633 e)) (ec99905_1511_1_657 e)

private theorem ec99905_1511_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_413) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_413 Bool.false (nat_lit 32767999) (ec99905_1511_1_734 e ec_h0)

private theorem ec99905_1511_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (Nat.add (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Nat.mul (Nat.succ n) (Nat.add (ec99905_1511_1_260 ec99905_1511_1_236) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_730 e (ec99905_1511_1_570 e ec99905_1511_1_236 (ec99905_1511_1_174 e) (ec99905_1511_1_560 e) (ec99905_1511_1_610 e))

private theorem ec99905_1511_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (Nat.add (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Nat.mul (Nat.succ (nat_lit 32767999)) (Nat.add (ec99905_1511_1_260 ec99905_1511_1_236) (Nat.add ec99905_1511_1_344 ec99905_1511_1_296))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_738 e (nat_lit 32767999)

private theorem ec99905_1511_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2417851565442282056540487680) ec99905_1511_1_257 (ec99905_1511_1_566 e)) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) Bool.true → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_739 e ((by decide +kernel))

private theorem ec99905_1511_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_350 ec99905_1511_1_450) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_735 e ((ec99905_1511_1_286 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_1511_1_286 e).1 (ec99905_1511_1_402 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_240 e) (ec99905_1511_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_213 e) (ec99905_1511_1_240 e) (ec99905_1511_1_558 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) (ec99905_1511_1_141 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99905_1511_1_239 e) (ec99905_1511_1_240 e) (ec99905_1511_1_386 e)))))

private theorem ec99905_1511_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_240 e) (ec99905_1511_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_294 ec99905_1511_1_304) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_668 e (ec99905_1511_1_641 e)

private theorem ec99905_1511_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_294 ec99905_1511_1_304) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_742 e (ec99905_1511_1_141 e)

private theorem ec99905_1511_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_1511_1_206 ec99905_1511_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_298 ec99905_1511_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_653 e (ec99905_1511_1_661 e)

private theorem ec99905_1511_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_298 ec99905_1511_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_744 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec99905_1511_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_507 Bool.false (nat_lit 32767999) (ec99905_1511_1_741 e ec_h0)

private theorem ec99905_1511_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_414 Bool.false (nat_lit 1) (ec99905_1511_1_743 e)

private theorem ec99905_1511_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 655359)) ec99905_1511_1_406) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_578 e ec99905_1511_1_406 Bool.true (nat_lit 655359) (ec99905_1511_1_745 e)

private theorem ec99905_1511_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1511_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) (Nat.add ec99905_1511_1_255 ec99905_1511_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_701 e (ec99905_1511_1_596 e ec99905_1511_1_143 (ec99905_1511_1_319 e) (ec99905_1511_1_554 e) (ec99905_1511_1_630 e))

private theorem ec99905_1511_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_275 ec99905_1511_1_379) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_711 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_425 e) (ec99905_1511_1_437 e) (ec99905_1511_1_432 e (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_438 e) (ec99905_1511_1_425 e) (ec99905_1511_1_428 e (ec99905_1511_1_438 e) (ec99905_1511_1_432 e (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_1511_1_426 e) (ec99905_1511_1_425 e) (ec99905_1511_1_428 e (ec99905_1511_1_426 e) (ec99905_1511_1_613 e))) (ec99905_1511_1_612 e)))) (ec99905_1511_1_618 e)))

private theorem ec99905_1511_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_421 ec99905_1511_1_517) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_421 ec99905_1511_1_517 Bool.false Bool.false (ec99905_1511_1_747 e)

private theorem ec99905_1511_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_1511_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_210 e) ec99905_1511_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_373 ec99905_1511_1_420) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_580 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_1511_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_210 e) ec99905_1511_1_60) ec99905_1511_1_373 ec99905_1511_1_420 (ec99905_1511_1_579 e (ec99905_1511_1_233 e) ec99905_1511_1_363 (nat_lit 65536) (ec99905_1511_1_570 e ec99905_1511_1_196 (ec99905_1511_1_233 e) (ec99905_1511_1_553 e) (ec99905_1511_1_621 e))) (ec99905_1511_1_726 e)

private theorem ec99905_1511_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_373 ec99905_1511_1_420) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_752 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec99905_1511_1_210 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec99905_1511_1_41 e) ec99905_1511_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec99905_1511_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_442) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_442 Bool.false (nat_lit 1) (ec99905_1511_1_750 e)

private theorem ec99905_1511_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_485 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_506 ec99905_1511_1_485) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_506 ec99905_1511_1_485 Bool.true Bool.true (ec99905_1511_1_753 e)

private theorem ec99905_1511_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_303 ec99905_1511_1_340) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_720 e (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec99905_1511_1_68 e) (ec99905_1511_1_70 e) (ec99905_1511_1_239 e) (ec99905_1511_1_213 e) (ec99905_1511_1_308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_213 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_1511_1_308 e)) (ec99905_1511_1_402 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec99905_1511_1_91 (ec99905_1511_1_482 e) (Nat.add ec99905_1511_1_235 ec99905_1511_1_392) (ec99905_1511_1_70 e) (ec99905_1511_1_239 e) (ec99905_1511_1_99 ec99905_1511_1_54) (ec99905_1511_1_97 (nat_lit 1)) (ec99905_1511_1_492 e ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e) (ec99905_1511_1_489 e)) (ec99905_1511_1_491 e (nat_lit 1) (ec99905_1511_1_239 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_1511_1_605 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_1511_1_495 e ec99905_1511_1_235 ec99905_1511_1_392 Bool.false Bool.false (ec99905_1511_1_496 e (ec99905_1511_1_240 e) (ec99905_1511_1_239 e) ec99905_1511_1_127 ec99905_1511_1_121 (ec99905_1511_1_491 e ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e) (ec99905_1511_1_586 e)) (ec99905_1511_1_492 e (nat_lit 1) (ec99905_1511_1_239 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_1511_1_605 e)) (ec99905_1511_1_386 e)) (ec99905_1511_1_495 e ec99905_1511_1_254 ec99905_1511_1_280 Bool.false Bool.false (ec99905_1511_1_496 e (ec99905_1511_1_213 e) (ec99905_1511_1_240 e) ec99905_1511_1_153 ec99905_1511_1_137 (ec99905_1511_1_491 e ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e) (ec99905_1511_1_555 e)) (ec99905_1511_1_492 e ec99905_1511_1_7 (ec99905_1511_1_240 e) (ec99905_1511_1_261 e) (ec99905_1511_1_586 e)) (ec99905_1511_1_141 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_1511_1_487 e) (ec99905_1511_1_70 e) (ec99905_1511_1_213 e) ec99905_1511_1_165 ec99905_1511_1_148 (ec99905_1511_1_491 e ec99905_1511_1_54 (ec99905_1511_1_70 e) (ec99905_1511_1_453 e) (ec99905_1511_1_489 e)) (ec99905_1511_1_492 e ec99905_1511_1_27 (ec99905_1511_1_213 e) (ec99905_1511_1_390 e) (ec99905_1511_1_555 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec99905_1511_1_70 e) ec99905_1511_1_40 (ec99905_1511_1_68 e) (ec99905_1511_1_70 e) (ec99905_1511_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_190 e) (ec99905_1511_1_70 e) (ec99905_1511_1_190 e) (ec99905_1511_1_85 e ec99905_1511_1_40 (ec99905_1511_1_190 e) ec99905_1511_1_40 (ec99905_1511_1_190 e) (ec99905_1511_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_1511_1_40) (ec99905_1511_1_201 e)) (ec99905_1511_1_78 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_1511_1_142 e (ec99905_1511_1_68 e)) (ec99905_1511_1_213 e) (ec99905_1511_1_291 e) (ec99905_1511_1_85 e (ec99905_1511_1_68 e) (ec99905_1511_1_190 e) (ec99905_1511_1_198 e) (ec99905_1511_1_291 e) (ec99905_1511_1_78 e) (ec99905_1511_1_89 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_1511_1_68 e) (ec99905_1511_1_190 e) ec99905_1511_1_40 (ec99905_1511_1_190 e) (ec99905_1511_1_201 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_1511_1_68 e) (ec99905_1511_1_70 e) (ec99905_1511_1_198 e) (ec99905_1511_1_190 e) (ec99905_1511_1_291 e) (ec99905_1511_1_89 e) (ec99905_1511_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_1511_1_68 e) ec99905_1511_1_40 (ec99905_1511_1_190 e) (ec99905_1511_1_190 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_1511_1_190 e))))) (ec99905_1511_1_549 e ec_h0) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_1511_1_32 e)).2 (ec99905_1511_1_402 e ec_h0))))))))

private theorem ec99905_1511_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_484 ec99905_1511_1_452) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_646 e (ec99905_1511_1_708 e)

private theorem ec99905_1511_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_599 e ec99905_1511_1_439 Bool.false (nat_lit 1) (ec99905_1511_1_756 e ec_h0)

private theorem ec99905_1511_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_444 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_377 ec99905_1511_1_408) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_598 e (ec99905_1511_1_444 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_311 e) (ec99905_1511_1_319 e)) ec99905_1511_1_377 ec99905_1511_1_408 (ec99905_1511_1_597 e ec99905_1511_1_237 (ec99905_1511_1_444 e) (ec99905_1511_1_589 e) (ec99905_1511_1_595 e)) (ec99905_1511_1_749 e)

private theorem ec99905_1511_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_234 e) (ec99905_1511_1_109 e (ec99905_1511_1_100 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_299 ec99905_1511_1_424) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_577 e (ec99905_1511_1_234 e) (ec99905_1511_1_109 e (ec99905_1511_1_100 e)) ec99905_1511_1_299 ec99905_1511_1_424 (ec99905_1511_1_570 e ec99905_1511_1_51 (ec99905_1511_1_234 e) (ec99905_1511_1_353 e) (ec99905_1511_1_635 e)) (ec99905_1511_1_717 e)

private theorem ec99905_1511_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_474 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_445 ec99905_1511_1_474) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_603 e ec99905_1511_1_445 ec99905_1511_1_474 Bool.false Bool.true (ec99905_1511_1_758 e ec_h0)

private theorem ec99905_1511_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_299 ec99905_1511_1_424) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_760 e ((ec99905_1511_1_171 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_1511_1_558 e ec_h0))

private theorem ec99905_1511_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_423 e) (ec99905_1511_1_434 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_266 ec99905_1511_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_695 e (ec99905_1511_1_680 e)

private theorem ec99905_1511_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_266 ec99905_1511_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_763 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_1511_1_418 e) (ec99905_1511_1_425 e) (ec99905_1511_1_405 e))

private theorem ec99905_1511_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_1511_1_494) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_494 Bool.false (nat_lit 32767999) (ec99905_1511_1_762 e ec_h0)

private theorem ec99905_1511_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_1511_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_599 e ec99905_1511_1_395 Bool.false (nat_lit 1) (ec99905_1511_1_764 e)

private theorem ec99905_1511_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_508 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_497 ec99905_1511_1_508) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_497 ec99905_1511_1_508 Bool.false Bool.false (ec99905_1511_1_765 e ec_h0)

private theorem ec99905_1511_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_272 ec99905_1511_1_342) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_725 e (ec99905_1511_1_665 e ec_h0)

private theorem ec99905_1511_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_461 ec99905_1511_1_511) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_689 e ec_h0 (ec99905_1511_1_713 e ec_h0)

private theorem ec99905_1511_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.mul (Nat.succ (nat_lit 32767998)) ec99905_1511_1_419) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_578 e ec99905_1511_1_419 Bool.true (nat_lit 32767998) (ec99905_1511_1_768 e ec_h0)

private theorem ec99905_1511_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_427 ec99905_1511_1_415) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_427 ec99905_1511_1_415 Bool.true Bool.false (ec99905_1511_1_770 e ec_h0)

private theorem ec99905_1511_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_289 ec99905_1511_1_409) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_682 e (ec99905_1511_1_748 e)

private theorem ec99905_1511_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_1511_1_311 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_106 e) (ec99905_1511_1_240 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_256 ec99905_1511_1_417) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_702 e (ec99905_1511_1_736 e)

private theorem ec99905_1511_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_479 ec99905_1511_1_403) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_649 e (ec99905_1511_1_766 e)

private theorem ec99905_1511_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_477 ec99905_1511_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_655 e ec_h0 (ec99905_1511_1_769 e ec_h0)

private theorem ec99905_1511_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_455 ec99905_1511_1_451) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_719 e (ec99905_1511_1_754 e)

private theorem ec99905_1511_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_456 ec99905_1511_1_533) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_712 e (ec99905_1511_1_757 e)

private theorem ec99905_1511_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_556 ec99905_1511_1_562) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_556 ec99905_1511_1_562 Bool.false Bool.true (ec99905_1511_1_775 e ec_h0)

private theorem ec99905_1511_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_497 ec99905_1511_1_508) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_767 e ec_h0 (ec99905_1511_1_746 e ec_h0)

private theorem ec99905_1511_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_512 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_542 ec99905_1511_1_512) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_575 e ec99905_1511_1_542 ec99905_1511_1_512 Bool.false Bool.true (ec99905_1511_1_779 e ec_h0)

private theorem ec99905_1511_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_427 ec99905_1511_1_415) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_771 e ec_h0 (ec99905_1511_1_737 e ec_h0)

private theorem ec99905_1511_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_441 ec99905_1511_1_515) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_733 e (ec99905_1511_1_774 e)

private theorem ec99905_1511_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_543 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_541 ec99905_1511_1_543) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_541 ec99905_1511_1_543 Bool.false Bool.false (ec99905_1511_1_782 e)

private theorem ec99905_1511_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_506 ec99905_1511_1_485) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_755 e (ec99905_1511_1_772 e)

private theorem ec99905_1511_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_548 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_538 ec99905_1511_1_548) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_538 ec99905_1511_1_548 Bool.true Bool.false (ec99905_1511_1_784 e)

private theorem ec99905_1511_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_421 ec99905_1511_1_517) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_751 e (ec99905_1511_1_776 e)

private theorem ec99905_1511_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_538 ec99905_1511_1_548) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_785 e (ec99905_1511_1_777 e)

private theorem ec99905_1511_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_542 ec99905_1511_1_512) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_780 e ec_h0 (ec99905_1511_1_781 e ec_h0)

private theorem ec99905_1511_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) ec99905_1511_1_606 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_575 e ec99905_1511_1_584 ec99905_1511_1_606 Bool.true Bool.true (ec99905_1511_1_787 e)

private theorem ec99905_1511_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_541 ec99905_1511_1_543) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_783 e (ec99905_1511_1_786 e)

private theorem ec99905_1511_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) ec99905_1511_1_590 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_583 ec99905_1511_1_590) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1511_1_603 e ec99905_1511_1_583 ec99905_1511_1_590 Bool.false Bool.true (ec99905_1511_1_790 e)

private theorem ec99905_1511_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_556 ec99905_1511_1_562) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_778 e ec_h0 (ec99905_1511_1_788 e ec_h0)

private theorem ec99905_1511_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_571 e) (Nat.add ec99905_1511_1_584 ec99905_1511_1_606) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_789 e (ec99905_1511_1_792 e ec_h0)

private theorem ec99905_1511_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_1511_1_401 e) (ec99905_1511_1_174 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_740 e (ec99905_1511_1_793 e ec_h0)

private theorem ec99905_1511_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_156 e) (ec99905_1511_1_318 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_156 e) (ec99905_1511_1_318 e)) (ec99905_1511_1_174 e) (ec99905_1511_1_401 e) (ec99905_1511_1_26 (nat_lit 2) (ec99905_1511_1_156 e) (ec99905_1511_1_308 e) (ec99905_1511_1_446 e ec_h0)) (ec99905_1511_1_794 e ec_h0)

private theorem ec99905_1511_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_1511_1_318 e) (ec99905_1511_1_156 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_1511_1_156 e) (ec99905_1511_1_318 e) (ec99905_1511_1_795 e ec_h0)

private theorem ec99905_1511_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_346 ec99905_1511_1_367) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_670 e (ec99905_1511_1_796 e ec_h0)

private theorem ec99905_1511_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1511_1_594 e) (Nat.add ec99905_1511_1_445 ec99905_1511_1_474) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1511_1_761 e ec_h0 (ec99905_1511_1_797 e ec_h0)

private theorem ec99905_1511_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) → @LT.lt Real Real.instLT (ec99905_1511_1_161 e) (ec99905_1511_1_418 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99905_1511_1_418 e) (ec99905_1511_1_161 e) h

private theorem ec99905_1511_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_437 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_418 e) (ec99905_1511_1_425 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_161 e) (ec99905_1511_1_418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_161 e) (ec99905_1511_1_170 e)) (ec99905_1511_1_799 e h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_1511_1_418 e) (ec99905_1511_1_425 e) (ec99905_1511_1_405 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_1511_1_425 e) (ec99905_1511_1_426 e) (ec99905_1511_1_613 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_1511_1_426 e) (ec99905_1511_1_438 e) (ec99905_1511_1_612 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_1511_1_438 e) (ec99905_1511_1_437 e) (ec99905_1511_1_618 e))

private theorem ec99905_1511_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7378697629483820648800) ec99905_1511_1_145 (ec99905_1511_1_514 e) (Nat.add ec99905_1511_1_499 ec99905_1511_1_540) (ec99905_1511_1_660 e (ec99905_1511_1_525 e ec99905_1511_1_505 ec99905_1511_1_500 Bool.false Bool.true (ec99905_1511_1_525 e ec99905_1511_1_381 ec99905_1511_1_416 Bool.false Bool.false (ec99905_1511_1_529 e ec99905_1511_1_361 Bool.false (nat_lit 99) (ec99905_1511_1_526 e (ec99905_1511_1_243 e) (ec99905_1511_1_64 e) ec99905_1511_1_195 ec99905_1511_1_258 (ec99905_1511_1_520 e ec99905_1511_1_28 (ec99905_1511_1_243 e) (ec99905_1511_1_189 e) (ec99905_1511_1_609 e)) (ec99905_1511_1_521 e ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e) (ec99905_1511_1_524 e)) (ec99905_1511_1_391 e ec_h0))) (ec99905_1511_1_529 e ec99905_1511_1_412 Bool.false (nat_lit 99) (ec99905_1511_1_530 e (ec99905_1511_1_140 e) (ec99905_1511_1_174 e) ec99905_1511_1_352 ec99905_1511_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec99905_1511_1_523 e) (ec99905_1511_1_64 e) (ec99905_1511_1_35 e) ec99905_1511_1_253 ec99905_1511_1_164 (ec99905_1511_1_520 e ec99905_1511_1_130 (ec99905_1511_1_64 e) (ec99905_1511_1_510 e) (ec99905_1511_1_524 e)) (ec99905_1511_1_520 e (nat_lit 1) (ec99905_1511_1_35 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800)) (ec99905_1511_1_614 e))) (ec99905_1511_1_521 e ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e) (ec99905_1511_1_587 e)) (ec99905_1511_1_480 e ec_h0)))) (ec99905_1511_1_704 e ec_h0 (ec99905_1511_1_529 e ec99905_1511_1_407 Bool.false (nat_lit 99) (ec99905_1511_1_526 e (ec99905_1511_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1511_1_35 e) ec99905_1511_1_208) ec99905_1511_1_246 ec99905_1511_1_325 (ec99905_1511_1_520 e ec99905_1511_1_115 (ec99905_1511_1_174 e) (ec99905_1511_1_488 e) (ec99905_1511_1_587 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_1511_1_523 e) (ec99905_1511_1_35 e) ec99905_1511_1_208 ec99905_1511_1_160 ec99905_1511_1_231 (ec99905_1511_1_521 e (nat_lit 1) (ec99905_1511_1_35 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800)) (ec99905_1511_1_614 e)) (ec99905_1511_1_527 e ec99905_1511_1_193 ec99905_1511_1_205 (nat_lit 1) (ec99905_1511_1_521 e ec99905_1511_1_57 ec99905_1511_1_193 (ec99905_1511_1_380 e) (ec99905_1511_1_608 e)))) (ec99905_1511_1_26 (nat_lit 1) (ec99905_1511_1_156 e) (ec99905_1511_1_8 e) (ec99905_1511_1_446 e ec_h0) (ec99905_1511_1_724 e (ec99905_1511_1_791 e (ec99905_1511_1_603 e ec99905_1511_1_552 ec99905_1511_1_550 Bool.true Bool.true (ec99905_1511_1_603 e ec99905_1511_1_436 ec99905_1511_1_536 Bool.true Bool.false (ec99905_1511_1_599 e ec99905_1511_1_422 Bool.true (nat_lit 1) (ec99905_1511_1_731 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec99905_1511_1_161 e) (ec99905_1511_1_418 e) (ec99905_1511_1_799 e h) (ec99905_1511_1_170 e)))) (ec99905_1511_1_718 e (ec99905_1511_1_599 e ec99905_1511_1_501 Bool.false (nat_lit 1) (ec99905_1511_1_759 e ((ec99905_1511_1_429 e).2.2.2.2.1 (ec99905_1511_1_800 e h)))))) (ec99905_1511_1_603 e ec99905_1511_1_486 ec99905_1511_1_519 Bool.false Bool.true (ec99905_1511_1_599 e ec99905_1511_1_483 Bool.false (nat_lit 1) (ec99905_1511_1_773 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99905_1511_1_72 e) (ec99905_1511_1_212 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec99905_1511_1_302 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_302 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_1511_1_437 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_302 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_309 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1511_1_437 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_1511_1_429 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1511_1_310 e) (ec99905_1511_1_309 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_1511_1_293 e)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99905_1511_1_310 e) (ec99905_1511_1_309 e) (ec99905_1511_1_242 e)))) (ec99905_1511_1_800 e h)))))) (ec99905_1511_1_798 e ec_h0))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma idle_size_oai :
    (Fintype.card e.Idle : ℝ) ≤ exp (e.k * e.ℓ) := by
  have eq : Fintype.card e.Clock = (e.n ^ Fintype.card e.B) ^ Fintype.card e.B := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card]
  unfold Idle
  rw [Fintype.card_prod, Fintype.card_prod, eq, Fintype.card_fun, ZMod.card]
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_1511_1_418 e) (ec99905_1511_1_161 e)) (ec99905_1511_1_801 e ec_h0)))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_oai
