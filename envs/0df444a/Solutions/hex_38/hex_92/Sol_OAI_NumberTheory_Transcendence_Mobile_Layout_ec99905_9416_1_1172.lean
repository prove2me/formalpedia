-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1172
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:46:25.321765+00:00
-- url     : https://prove2.me/submissions/f534d317-0fa5-4721-818b-818fe59ecd7d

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
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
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
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9416_1_30 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add a (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule a (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e)

private theorem ec99905_9416_1_76 :
    @Eq Real ec99905_9416_1_63 ec99905_9416_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_9416_1_63

private theorem ec99905_9416_1_114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9416_1_102 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_102 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9416_1_102 e)

private theorem ec99905_9416_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_9416_1_102 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_102 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9416_1_102 e)

private theorem ec99905_9416_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_102 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_102 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_9416_1_102 e)

private theorem ec99905_9416_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_102 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_102 e) y) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_102 e) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) x y)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_9416_1_102 e)

private theorem ec99905_9416_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_9416_1_145 e a) ec99905_9416_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_145 e a) ec99905_9416_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_9416_1_145 e a) ec99905_9416_1_104

private theorem ec99905_9416_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_297 e a) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_297 e a) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9416_1_297 e a)

private theorem ec99905_9416_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_297 e a) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_297 e a) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_9416_1_297 e a)

private theorem ec99905_9416_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_306 e a) (ec99905_9416_1_306 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9416_1_306 e a)

private theorem ec99905_9416_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y a_1 b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_297 e a) x) a_1 → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_297 e a) y) b → @Eq Real x y → @Eq Real a_1 b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_9416_1_297 e a)

private theorem ec99905_9416_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a y a_1 b c : Real), @Eq Real (ec99905_9416_1_297 e a) a_1 → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a_1 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_297 e a) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9416_1_297 e a)

private theorem ec99905_9416_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9416_1_405 e) (ec99905_9416_1_405 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9416_1_405 e)

private theorem ec99905_9416_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec99905_9416_1_433 e a)) (ec99905_9416_1_433 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_9416_1_433 e a)

private theorem ec99905_9416_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9416_1_433 e a) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_9416_1_433 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_9416_1_433 e a)

private theorem ec99905_9416_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_455 e a) (ec99905_9416_1_455 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9416_1_455 e a)

private theorem ec99905_9416_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_541 e a) (ec99905_9416_1_541 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9416_1_541 e a)

private theorem ec99905_9416_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_424 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_424 (ec99905_9416_1_878 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1106804644422573106560) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1106804644422573106560) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1106804644422573106560) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)

private theorem ec99905_9416_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99905_9416_1_879 e a)

private theorem ec99905_9416_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_416 (ec99905_9416_1_876 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_416 (ec99905_9416_1_453 e a) (ec99905_9416_1_876 e a) (ec99905_9416_1_882 e a)

private theorem ec99905_9416_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_390 (ec99905_9416_1_872 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_390 (ec99905_9416_1_541 e a) (ec99905_9416_1_872 e a) (ec99905_9416_1_917 e a)

private theorem ec99905_9416_1_943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_381 (ec99905_9416_1_867 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_381 (ec99905_9416_1_455 e a) (ec99905_9416_1_867 e a) (ec99905_9416_1_934 e a)

private theorem ec99905_9416_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_346 (ec99905_9416_1_864 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_346 (ec99905_9416_1_528 e a) (ec99905_9416_1_864 e a) (ec99905_9416_1_943 e a)

private theorem ec99905_9416_1_948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_327 (ec99905_9416_1_861 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_327 (ec99905_9416_1_145 e a) (ec99905_9416_1_861 e a) (ec99905_9416_1_947 e a)

private theorem ec99905_9416_1_949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_308 (ec99905_9416_1_857 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_308 (ec99905_9416_1_297 e a) (ec99905_9416_1_857 e a) (ec99905_9416_1_948 e a)

private theorem ec99905_9416_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.mul (Nat.succ (nat_lit 31)) ec99905_9416_1_741) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_885 e a ec99905_9416_1_741 Bool.false (nat_lit 31) (ec99905_9416_1_890 e a (ec99905_9416_1_541 e a) (ec99905_9416_1_479 e a) ec99905_9416_1_617 ec99905_9416_1_625 (ec99905_9416_1_880 e a ec99905_9416_1_390 (ec99905_9416_1_541 e a) (ec99905_9416_1_872 e a) (ec99905_9416_1_917 e a)) (ec99905_9416_1_887 e a (ec99905_9416_1_453 e a) ec99905_9416_1_622 (nat_lit 6) (ec99905_9416_1_881 e a ec99905_9416_1_416 (ec99905_9416_1_453 e a) (ec99905_9416_1_876 e a) (ec99905_9416_1_882 e a))) (ec99905_9416_1_313 e a (ec99905_9416_1_282 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec99905_9416_1_102 e)) (ec99905_9416_1_541 e a) (ec99905_9416_1_479 e a) (ec99905_9416_1_543 e a) (ec99905_9416_1_311 e a (nat_lit 6) (ec99905_9416_1_102 e) (ec99905_9416_1_453 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9416_1_453 e a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99905_9416_1_282 e) (ec99905_9416_1_102 e) Bool.false (nat_lit 6) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_9416_1_95 (ec99905_9416_1_102 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_9416_1_34)))))

private theorem ec99905_9416_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_9416_1_297 e a)) (Nat.mul (nat_lit 4) ec99905_9416_1_577) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_887 e a (ec99905_9416_1_297 e a) ec99905_9416_1_577 (nat_lit 4) (ec99905_9416_1_881 e a ec99905_9416_1_308 (ec99905_9416_1_297 e a) (ec99905_9416_1_857 e a) (ec99905_9416_1_948 e a))

private theorem ec99905_9416_1_962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_284 (ec99905_9416_1_824 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_284 (ec99905_9416_1_581 e a) (ec99905_9416_1_824 e a) (ec99905_9416_1_949 e a)

private theorem ec99905_9416_1_977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_263 (ec99905_9416_1_798 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_263 (ec99905_9416_1_374 e a) (ec99905_9416_1_798 e a) (ec99905_9416_1_962 e a)

private theorem ec99905_9416_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_243 (ec99905_9416_1_779 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_243 a (ec99905_9416_1_779 e a) (ec99905_9416_1_977 e a)

private theorem ec99905_9416_1_1006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_227 (ec99905_9416_1_772 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_227 (OAI.NumberTheory.Transcendence.Mobile.Layout.quota e) (ec99905_9416_1_772 e a) (ec99905_9416_1_996 e a)

private theorem ec99905_9416_1_1013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_207 (ec99905_9416_1_765 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_207 (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e) (ec99905_9416_1_765 e a) (ec99905_9416_1_1006 e a)

private theorem ec99905_9416_1_1020 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_192 (ec99905_9416_1_751 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_192 (ec99905_9416_1_102 e) (ec99905_9416_1_751 e a) (ec99905_9416_1_1013 e a)

private theorem ec99905_9416_1_1025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_455 e a) (ec99905_9416_1_333 e a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_609 ec99905_9416_1_594) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_890 e a (ec99905_9416_1_455 e a) (ec99905_9416_1_333 e a) ec99905_9416_1_609 ec99905_9416_1_594 (ec99905_9416_1_880 e a ec99905_9416_1_381 (ec99905_9416_1_455 e a) (ec99905_9416_1_867 e a) (ec99905_9416_1_934 e a)) (ec99905_9416_1_956 e a)

private theorem ec99905_9416_1_1030 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (ec99905_9416_1_218 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424 ec99905_9416_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_881 e a ec99905_9416_1_159 (ec99905_9416_1_218 e) (ec99905_9416_1_733 e a) (ec99905_9416_1_1020 e a)

private theorem ec99905_9416_1_1031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_159 (ec99905_9416_1_733 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_159 (ec99905_9416_1_218 e) (ec99905_9416_1_733 e a) (ec99905_9416_1_1020 e a)

private theorem ec99905_9416_1_1034 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_609 ec99905_9416_1_594) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1025 e a (ec99905_9416_1_313 e a ec99905_9416_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec99905_9416_1_63) (ec99905_9416_1_455 e a) (ec99905_9416_1_333 e a) (ec99905_9416_1_466 e a) (ec99905_9416_1_311 e a (nat_lit 4) ec99905_9416_1_63 (ec99905_9416_1_297 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_9416_1_433 e a) (ec99905_9416_1_297 e a) (ec99905_9416_1_433 e a) (ec99905_9416_1_314 e a ec99905_9416_1_63 (ec99905_9416_1_433 e a) ec99905_9416_1_63 (ec99905_9416_1_433 e a) (ec99905_9416_1_310 e a) ec99905_9416_1_76 (ec99905_9416_1_442 e a)) (ec99905_9416_1_310 e a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9416_1_96 ec99905_9416_1_63 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec99905_9416_1_38)))

private theorem ec99905_9416_1_1040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_122 (ec99905_9416_1_697 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_122 ec99905_9416_1_245 (ec99905_9416_1_697 e a) (ec99905_9416_1_1031 e a)

private theorem ec99905_9416_1_1042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.mul (Nat.succ (nat_lit 31)) ec99905_9416_1_731) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_885 e a ec99905_9416_1_731 Bool.false (nat_lit 31) (ec99905_9416_1_1034 e a)

private theorem ec99905_9416_1_1047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (ec99905_9416_1_214 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424 ec99905_9416_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_881 e a ec99905_9416_1_82 (ec99905_9416_1_214 e a) (ec99905_9416_1_643 e a) (ec99905_9416_1_1040 e a)

private theorem ec99905_9416_1_1049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_82 (ec99905_9416_1_643 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_82 (ec99905_9416_1_214 e a) (ec99905_9416_1_643 e a) (ec99905_9416_1_1040 e a)

private theorem ec99905_9416_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) ec99905_9416_1_742 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_734 ec99905_9416_1_742) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_888 e a ec99905_9416_1_734 ec99905_9416_1_742 Bool.false Bool.false (ec99905_9416_1_1042 e a)

private theorem ec99905_9416_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_50 (ec99905_9416_1_457 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_50 (ec99905_9416_1_405 e) (ec99905_9416_1_457 e a) (ec99905_9416_1_1049 e a)

private theorem ec99905_9416_1_1057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (ec99905_9416_1_405 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424 ec99905_9416_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_881 e a ec99905_9416_1_50 (ec99905_9416_1_405 e) (ec99905_9416_1_457 e a) (ec99905_9416_1_1049 e a)

private theorem ec99905_9416_1_1058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (ec99905_9416_1_218 e) ec99905_9416_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_214 e a) (ec99905_9416_1_218 e)) (Nat.add ec99905_9416_1_499 ec99905_9416_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_884 e a (ec99905_9416_1_214 e a) (ec99905_9416_1_218 e) ec99905_9416_1_499 ec99905_9416_1_511 (ec99905_9416_1_1047 e a)

private theorem ec99905_9416_1_1064 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a) ec99905_9416_1_6 (ec99905_9416_1_363 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_883 e a ec99905_9416_1_6 ec99905_9416_1_63 (ec99905_9416_1_363 e a) (ec99905_9416_1_1055 e a)

private theorem ec99905_9416_1_1067 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (ec99905_9416_1_306 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_424 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_881 e a (nat_lit 1) (ec99905_9416_1_306 e a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1106804644422573106560)) (ec99905_9416_1_1064 e a)

private theorem ec99905_9416_1_1068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1106804644422573106560) ec99905_9416_1_424 (ec99905_9416_1_878 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9416_1_306 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_424 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_880 e a (nat_lit 1) (ec99905_9416_1_306 e a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1106804644422573106560)) (ec99905_9416_1_1064 e a)

private theorem ec99905_9416_1_1073 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (ec99905_9416_1_405 e) ec99905_9416_1_481 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_306 e a) (ec99905_9416_1_405 e)) (Nat.add ec99905_9416_1_452 ec99905_9416_1_481) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_884 e a (ec99905_9416_1_306 e a) (ec99905_9416_1_405 e) ec99905_9416_1_452 ec99905_9416_1_481 (ec99905_9416_1_1067 e a)

private theorem ec99905_9416_1_1075 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (ec99905_9416_1_408 e a) ec99905_9416_1_660 → @Eq Real (ec99905_9416_1_306 e a) (ec99905_9416_1_408 e a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_448 ec99905_9416_1_660) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_890 e a (ec99905_9416_1_306 e a) (ec99905_9416_1_408 e a) ec99905_9416_1_448 ec99905_9416_1_660 (ec99905_9416_1_1068 e a)

private theorem ec99905_9416_1_1100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_734 ec99905_9416_1_742) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1052 e a (ec99905_9416_1_950 e a)

private theorem ec99905_9416_1_1109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) ec99905_9416_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_808 ec99905_9416_1_822) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_888 e a ec99905_9416_1_808 ec99905_9416_1_822 Bool.false Bool.false (ec99905_9416_1_1100 e a)

private theorem ec99905_9416_1_1117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_214 e a) (ec99905_9416_1_218 e)) (Nat.add ec99905_9416_1_499 ec99905_9416_1_511) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1058 e a (ec99905_9416_1_1030 e a)

private theorem ec99905_9416_1_1135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_879 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9416_1_306 e a) (ec99905_9416_1_405 e)) (Nat.add ec99905_9416_1_452 ec99905_9416_1_481) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1073 e a (ec99905_9416_1_1057 e a)

private theorem ec99905_9416_1_1138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_453 e a) (ec99905_9416_1_566 e a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_623 ec99905_9416_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_890 e a (ec99905_9416_1_453 e a) (ec99905_9416_1_566 e a) ec99905_9416_1_623 ec99905_9416_1_645 (ec99905_9416_1_880 e a ec99905_9416_1_416 (ec99905_9416_1_453 e a) (ec99905_9416_1_876 e a) (ec99905_9416_1_882 e a)) (ec99905_9416_1_1135 e a)

private theorem ec99905_9416_1_1139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_623 ec99905_9416_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1138 e a (ec99905_9416_1_131 e (ec99905_9416_1_297 e a) (ec99905_9416_1_357 e a) (ec99905_9416_1_453 e a) (ec99905_9416_1_566 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_9416_1_209 e (ec99905_9416_1_297 e a)) (ec99905_9416_1_453 e a) (ec99905_9416_1_532 e a) (ec99905_9416_1_118 e (ec99905_9416_1_297 e a) (ec99905_9416_1_259 e) (ec99905_9416_1_433 e a) (ec99905_9416_1_532 e a) (ec99905_9416_1_114 e) (ec99905_9416_1_310 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_9416_1_102 e) ec99905_9416_1_63 (ec99905_9416_1_433 e a) (ec99905_9416_1_433 e a) (ec99905_9416_1_438 e a))) (ec99905_9416_1_314 e a (ec99905_9416_1_102 e) (ec99905_9416_1_433 e a) (ec99905_9416_1_259 e) (ec99905_9416_1_532 e a) (ec99905_9416_1_310 e a) (ec99905_9416_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_9416_1_102 e) (ec99905_9416_1_433 e a) ec99905_9416_1_63 (ec99905_9416_1_433 e a) (ec99905_9416_1_442 e a)))) (ec99905_9416_1_138 e (ec99905_9416_1_145 e a) ec99905_9416_1_245 (ec99905_9416_1_306 e a) (ec99905_9416_1_405 e) (ec99905_9416_1_312 e a) (ec99905_9416_1_420 e)) (ec99905_9416_1_251 e a))

private theorem ec99905_9416_1_1140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.mul (Nat.succ (nat_lit 191)) ec99905_9416_1_746) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_885 e a ec99905_9416_1_746 Bool.false (nat_lit 191) (ec99905_9416_1_1139 e a)

private theorem ec99905_9416_1_1141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) ec99905_9416_1_735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_748 ec99905_9416_1_735) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_888 e a ec99905_9416_1_748 ec99905_9416_1_735 Bool.false Bool.false (ec99905_9416_1_1140 e a)

private theorem ec99905_9416_1_1145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_306 e a) (ec99905_9416_1_408 e a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_448 ec99905_9416_1_660) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1075 e a (ec99905_9416_1_1117 e a)

private theorem ec99905_9416_1_1146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_448 ec99905_9416_1_660) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1145 e a (ec99905_9416_1_131 e (ec99905_9416_1_145 e a) (ec99905_9416_1_33 e a) (ec99905_9416_1_306 e a) (ec99905_9416_1_408 e a) (ec99905_9416_1_312 e a) (ec99905_9416_1_138 e a (OAI.NumberTheory.Transcendence.Mobile.Layout.bits e) (ec99905_9416_1_214 e a) (ec99905_9416_1_218 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9416_1_214 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9416_1_218 e))) (ec99905_9416_1_30 e a))

private theorem ec99905_9416_1_1147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.mul (Nat.succ (nat_lit 191)) ec99905_9416_1_729) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_885 e a ec99905_9416_1_729 Bool.false (nat_lit 191) (ec99905_9416_1_1146 e a)

private theorem ec99905_9416_1_1165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_748 ec99905_9416_1_735) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1141 e a (ec99905_9416_1_1147 e a)

private theorem ec99905_9416_1_1171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_808 ec99905_9416_1_822) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1109 e a (ec99905_9416_1_1165 e a)

private theorem ec99905_9416_1_1172_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) ec99905_9416_1_866 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_879 e a) (Nat.add ec99905_9416_1_869 ec99905_9416_1_866) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_888 e a ec99905_9416_1_869 ec99905_9416_1_866 Bool.false Bool.true (ec99905_9416_1_1171 e a)

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1172_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1172_oai
