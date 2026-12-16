-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2836_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:53.054985+00:00
-- url     : https://prove2.me/submissions/84b0ddc4-f026-42ec-bf18-9646e1de0307

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_35.hex_d6.Thm_OAI_NumberTheory_ABC_Effective_Params_primes_card_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
import Theorems.hex_2c.hex_36.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_q842
import Theorems.hex_0d.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_q842
import Theorems.hex_d3.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_q842
import Theorems.hex_5a.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_d7.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right_q842
import Theorems.hex_72.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_a6.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revEq_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842

section
-- module Solutions.OAIQ842AE.ABC_ScaleBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

instance instNeZeroNatMstar : NeZero σ.mstar := ⟨σ.mstar_pos_q842.ne'⟩

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Generate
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
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

private theorem ec59007_541_1_369 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_372 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_374 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_375 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_66 ec59007_541_1_313 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_379 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_370

private theorem ec59007_541_1_381 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_370

private theorem ec59007_541_1_382 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_370

private theorem ec59007_541_1_431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_435 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_438 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_122 ec59007_541_1_394 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_440 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_437

private theorem ec59007_541_1_441 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_437

private theorem ec59007_541_1_442 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_437

private theorem ec59007_541_1_443 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_437

private theorem ec59007_541_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_437

private theorem ec59007_541_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_67 ec59007_541_1_409 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_455 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_73 ec59007_541_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_462 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_460

private theorem ec59007_541_1_463 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_461

private theorem ec59007_541_1_464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_460

private theorem ec59007_541_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_461

private theorem ec59007_541_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_461

private theorem ec59007_541_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_541_1_473 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_541_1_473 p))) (ec59007_541_1_473 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_541_1_473 p)

private theorem ec59007_541_1_493 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) ec59007_541_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52)) (Nat.mul n ec59007_541_1_158) :=
  ec59007_541_1_443 ec59007_541_1_52 ec59007_541_1_158

private theorem ec59007_541_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_37 ec59007_541_1_240 :=
  ec59007_541_1_369 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375

private theorem ec59007_541_1_589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_74 ec59007_541_1_308 :=
  ec59007_541_1_435 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438

private theorem ec59007_541_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_39 ec59007_541_1_358 :=
  ec59007_541_1_453 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455

private theorem ec59007_541_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_42 ec59007_541_1_239 :=
  ec59007_541_1_449 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450

private theorem ec59007_541_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_18 ec59007_541_1_160 :=
  ec59007_541_1_369 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565

private theorem ec59007_541_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_20 ec59007_541_1_125 :=
  ec59007_541_1_449 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593

private theorem ec59007_541_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_40 ec59007_541_1_242 :=
  ec59007_541_1_435 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589

private theorem ec59007_541_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_0 ec59007_541_1_163 :=
  ec59007_541_1_453 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592

private theorem ec59007_541_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_7 ec59007_541_1_140 :=
  ec59007_541_1_435 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614

private theorem ec59007_541_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 (nat_lit 1)) :=
  ec59007_541_1_439 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624

private theorem ec59007_541_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47148106964970537821208832288000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47148106964970537821208832288000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47148106964970537821208832288000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_307 (ec59007_541_1_665 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)

private theorem ec59007_541_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_541_1_669 p)

private theorem ec59007_541_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_296 (ec59007_541_1_663 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p)

private theorem ec59007_541_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_283 (ec59007_541_1_661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_283 (ec59007_541_1_29 p) (ec59007_541_1_661 p) (ec59007_541_1_686 p)

private theorem ec59007_541_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_278 (ec59007_541_1_659 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_278 (ec59007_541_1_250 p) (ec59007_541_1_659 p) (ec59007_541_1_690 p)

private theorem ec59007_541_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_258 (ec59007_541_1_642 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_258 (ec59007_541_1_276 p) (ec59007_541_1_642 p) (ec59007_541_1_692 p)

private theorem ec59007_541_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_244 (ec59007_541_1_639 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_244 (ec59007_541_1_248 p) (ec59007_541_1_639 p) (ec59007_541_1_696 p)

private theorem ec59007_541_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_238 (ec59007_541_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_238 (ec59007_541_1_273 p) (ec59007_541_1_633 p) (ec59007_541_1_699 p)

private theorem ec59007_541_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_226 (ec59007_541_1_627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_226 (ec59007_541_1_473 p) (ec59007_541_1_627 p) (ec59007_541_1_702 p)

private theorem ec59007_541_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (ec59007_541_1_478 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_307 ec59007_541_1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_666 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p) ec59007_541_1_211 (ec59007_541_1_617 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_667 p ec59007_541_1_211 (ec59007_541_1_478 p) (ec59007_541_1_617 p) (ec59007_541_1_705 p)

private theorem ec59007_541_1_726 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (Nat.add ec59007_541_1_349 ec59007_541_1_519) ec59007_541_1_95 ec59007_541_1_58 (Nat.mul (nat_lit 5865) ec59007_541_1_138) (Nat.mul (nat_lit 256) ec59007_541_1_189) (ec59007_541_1_444 ec59007_541_1_52 ec59007_541_1_138 (nat_lit 5865) (ec59007_541_1_431 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624)) (ec59007_541_1_443 ec59007_541_1_28 ec59007_541_1_189 (nat_lit 256) (ec59007_541_1_439 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614)) (nat_lit 499) ((by decide +kernel)) (ec59007_541_1_440 ec59007_541_1_349 ec59007_541_1_519 Bool.true Bool.true (ec59007_541_1_441 ec59007_541_1_319 Bool.true (nat_lit 12799) (ec59007_541_1_442 ec59007_541_1_85 ec59007_541_1_57 ec59007_541_1_187 ec59007_541_1_234 (ec59007_541_1_493 (nat_lit 69) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_25 ec59007_541_1_223 (nat_lit 100) (ec59007_541_1_431 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (Nat.add ec59007_541_1_274 ec59007_541_1_293) ec59007_541_1_85 ec59007_541_1_57 (Nat.mul (nat_lit 69) ec59007_541_1_120) (Nat.mul (nat_lit 100) ec59007_541_1_181) (ec59007_541_1_462 ec59007_541_1_52 ec59007_541_1_120 (nat_lit 69) (ec59007_541_1_452 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_464 ec59007_541_1_25 ec59007_541_1_181 (nat_lit 100) (ec59007_541_1_447 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_460 ec59007_541_1_274 ec59007_541_1_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_460 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_162 ec59007_541_1_194 (ec59007_541_1_464 ec59007_541_1_52 ec59007_541_1_124 (nat_lit 69) (ec59007_541_1_447 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_462 ec59007_541_1_245 ec59007_541_1_159 (nat_lit 100) (ec59007_541_1_452 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_460 ec59007_541_1_281 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_460 ec59007_541_1_245 ec59007_541_1_25 ec59007_541_1_156 ec59007_541_1_192 (ec59007_541_1_447 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592) (ec59007_541_1_452 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_541_1_440 ec59007_541_1_332 ec59007_541_1_422 Bool.true Bool.false (ec59007_541_1_441 ec59007_541_1_309 Bool.true (nat_lit 99) (ec59007_541_1_442 ec59007_541_1_96 ec59007_541_1_62 ec59007_541_1_199 ec59007_541_1_221 (ec59007_541_1_493 (nat_lit 20493) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_26 ec59007_541_1_210 (nat_lit 1280) (ec59007_541_1_431 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (Nat.add ec59007_541_1_294 ec59007_541_1_301) ec59007_541_1_96 ec59007_541_1_62 (Nat.mul (nat_lit 20493) ec59007_541_1_105) (Nat.mul (nat_lit 1280) ec59007_541_1_198) (ec59007_541_1_381 ec59007_541_1_52 ec59007_541_1_105 (nat_lit 20493) (ec59007_541_1_374 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_382 ec59007_541_1_26 ec59007_541_1_198 (nat_lit 1280) (ec59007_541_1_372 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_370 ec59007_541_1_294 ec59007_541_1_301 Bool.true Bool.false (ec59007_541_1_379 ec59007_541_1_279 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_370 ec59007_541_1_96 ec59007_541_1_53 ec59007_541_1_147 ec59007_541_1_197 (ec59007_541_1_382 ec59007_541_1_52 ec59007_541_1_108 (nat_lit 20493) (ec59007_541_1_372 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_381 ec59007_541_1_27 ec59007_541_1_151 (nat_lit 12800) (ec59007_541_1_374 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (Nat.add ec59007_541_1_317 ec59007_541_1_304) ec59007_541_1_96 ec59007_541_1_53 (Nat.mul (nat_lit 20493) ec59007_541_1_157) (Nat.mul (nat_lit 12800) ec59007_541_1_130) (ec59007_541_1_466 ec59007_541_1_52 ec59007_541_1_157 (nat_lit 20493) (ec59007_541_1_448 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_465 ec59007_541_1_27 ec59007_541_1_130 (nat_lit 12800) (ec59007_541_1_458 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_461 ec59007_541_1_317 ec59007_541_1_304 Bool.true Bool.false (ec59007_541_1_463 ec59007_541_1_298 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_461 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_188 ec59007_541_1_202 (ec59007_541_1_465 ec59007_541_1_52 ec59007_541_1_165 (nat_lit 69) (ec59007_541_1_458 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_466 ec59007_541_1_245 ec59007_541_1_176 (nat_lit 100) (ec59007_541_1_448 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_541_1_463 ec59007_541_1_284 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_27) ec59007_541_1_205 ec59007_541_1_145 (ec59007_541_1_465 ec59007_541_1_245 ec59007_541_1_191 (nat_lit 594) (ec59007_541_1_458 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) (ec59007_541_1_466 ec59007_541_1_27 ec59007_541_1_126 (nat_lit 256) (ec59007_541_1_448 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_541_1_379 ec59007_541_1_285 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_27) ec59007_541_1_26 ec59007_541_1_186 ec59007_541_1_184 (ec59007_541_1_382 ec59007_541_1_27 ec59007_541_1_169 (nat_lit 10) (ec59007_541_1_372 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (ec59007_541_1_374 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_541_1_441 ec59007_541_1_412 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_541_1_60 ec59007_541_1_26) ec59007_541_1_28 ec59007_541_1_344 ec59007_541_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_541_1_437 ec59007_541_1_60 ec59007_541_1_26 ec59007_541_1_232 ec59007_541_1_206 (ec59007_541_1_443 ec59007_541_1_25 ec59007_541_1_220 (nat_lit 10) (ec59007_541_1_439 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (ec59007_541_1_439 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (ec59007_541_1_431 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))))))

private theorem ec59007_541_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) ec59007_541_1_25 ec59007_541_1_476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_678 p (ec59007_541_1_478 p) ec59007_541_1_25 ec59007_541_1_407 ec59007_541_1_476 (ec59007_541_1_714 p)

private theorem ec59007_541_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47148106964970537821208832288000) ec59007_541_1_307 (ec59007_541_1_665 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_541_1_521 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_307 ec59007_541_1_193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_668 p ec59007_541_1_193 (ec59007_541_1_521 p) (ec59007_541_1_588 p) (ec59007_541_1_716 p)

private theorem ec59007_541_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_566 → @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_676 p (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) ec59007_541_1_396 ec59007_541_1_566 (ec59007_541_1_731 p)

private theorem ec59007_541_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_541_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) (Nat.add ec59007_541_1_407 ec59007_541_1_476) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_727 p (ec59007_541_1_666 p ec59007_541_1_296 ec59007_541_1_25 (ec59007_541_1_663 p) (ec59007_541_1_670 p))

private theorem ec59007_541_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_541_1_521 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_541_1_478 p) ec59007_541_1_25) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_753 p (ec59007_541_1_763 p)

private theorem ec59007_541_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_541_1_669 p) (Nat.add ec59007_541_1_396 ec59007_541_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_541_1_855 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_541_1_516 p) (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_541_1_235 (ec59007_541_1_475 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec59007_541_1_474 p).1)

open OAI.NumberTheory.Transcendence.Tensor

private theorem ec59007_1931_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1931_1_14 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_1931_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_12 p).1

private theorem ec59007_1931_1_40 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_12 p).2

private theorem ec59007_1931_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_1931_1_31 p))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_1931_1_31 p)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec59007_1931_1_31 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_1931_1_31 p)

private theorem ec59007_1931_1_51 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_40 p).1

private theorem ec59007_1931_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_40 p).2

private theorem ec59007_1931_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec59007_1931_1_57 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_53 p).2

private theorem ec59007_1931_1_84 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_1931_1_86 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_57 p).2

private theorem ec59007_1931_1_92 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_86 p).1

private theorem ec59007_1931_1_117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LE.le Real Real.instLE (ec59007_1931_1_68 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1931_1_68 p)

private theorem ec59007_1931_1_133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (ec59007_1931_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1931_1_73 p)

private theorem ec59007_1931_1_137 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec59007_1931_1_99 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_1931_1_99 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1931_1_99

private theorem ec59007_1931_1_146 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec59007_1931_1_167 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_142) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_1931_1_142 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_1931_1_142

private theorem ec59007_1931_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_142) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_1931_1_142

private theorem ec59007_1931_1_173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_142), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 s ec59007_1931_1_142 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_1931_1_142

private theorem ec59007_1931_1_174 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_142) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_1931_1_142

private theorem ec59007_1931_1_177 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_123) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec59007_1931_1_123 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_1931_1_123

private theorem ec59007_1931_1_185 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_123), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 s ec59007_1931_1_123 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_1931_1_123

private theorem ec59007_1931_1_188 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1931_1_142) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_1931_1_142

private theorem ec59007_1931_1_204 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_1931_1_123

private theorem ec59007_1931_1_205 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_1931_1_123

private theorem ec59007_1931_1_211 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec59007_1931_1_123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_1931_1_123

private theorem ec59007_1931_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_66 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_66 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_66 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_66 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_66 p) → @LE.le Real Real.instLE (ec59007_1931_1_66 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)).2.2.2.2

private theorem ec59007_1931_1_268 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_1931_1_270 :
    @LE.le Real Real.instLE ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec59007_1931_1_272 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_1931_1_273 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_1931_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec59007_1931_1_66 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_66 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_66 p) → @LE.le Real Real.instLE (ec59007_1931_1_66 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_253 p).2.2

private theorem ec59007_1931_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62 ((by decide +kernel))).2

private theorem ec59007_1931_1_279 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec59007_1931_1_273.1

private theorem ec59007_1931_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_54 p ec59007_1931_1_63 ((by decide +kernel))).2

private theorem ec59007_1931_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_280 p).2.1

private theorem ec59007_1931_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_278 p).2.1

private theorem ec59007_1931_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_54 p ec59007_1931_1_89 ((by decide +kernel))).2.2.1

private theorem ec59007_1931_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (ec59007_1931_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_133 p ec59007_1931_1_78 ((by decide +kernel))).2

private theorem ec59007_1931_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_68 p) → @LE.le Real Real.instLE (ec59007_1931_1_68 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_117 p ec59007_1931_1_75 ((by decide +kernel))).2

private theorem ec59007_1931_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_73 p) → @LE.le Real Real.instLE (ec59007_1931_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_133 p ec59007_1931_1_72 ((by decide +kernel))).2

private theorem ec59007_1931_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_340 p).2.1

private theorem ec59007_1931_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_73 p) ec59007_1931_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_342 p).2.1

private theorem ec59007_1931_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_341 p).2.1

private theorem ec59007_1931_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1931_1_68 p) ec59007_1931_1_65)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1931_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_117 p ec59007_1931_1_65 ((by decide +kernel))).2.2.1

private theorem ec59007_1931_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1931_1_401 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_401 p))) (ec59007_1931_1_401 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1931_1_401 p)

private theorem ec59007_1931_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1931_1_403 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_403 p))) (ec59007_1931_1_403 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1931_1_403 p)

private theorem ec59007_1931_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_400 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1931_1_400 p)

private theorem ec59007_1931_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1931_1_401 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_404 p).1

private theorem ec59007_1931_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_403 p))) (ec59007_1931_1_403 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_411 p).2

private theorem ec59007_1931_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1931_1_401 p))) (ec59007_1931_1_401 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_404 p).2

private theorem ec59007_1931_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1931_1_403 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_411 p).1

private theorem ec59007_1931_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_402 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_402 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_402 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_402 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (@LE.le Real Real.instLE (ec59007_1931_1_402 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1931_1_402 p)

private theorem ec59007_1931_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_402 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_402 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_425 p).1

private theorem ec59007_1931_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_381 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1931_1_381 p) (ec59007_1931_1_51 p)

private theorem ec59007_1931_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_381 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1931_1_381 p) (ec59007_1931_1_51 p)

private theorem ec59007_1931_1_472 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_1931_1_379 ec59007_1931_1_77) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_1931_1_77) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_1931_1_77) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_1931_1_379 ec59007_1931_1_77 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_1931_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_1931_1_373 (ec59007_1931_1_101 p)) (ec59007_1931_1_101 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1931_1_373 (ec59007_1931_1_101 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec59007_1931_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_489 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_489 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_489 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_489 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p))) (@LE.le Real Real.instLE (ec59007_1931_1_489 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1931_1_489 p)

private theorem ec59007_1931_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_489 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_500 p).1

private theorem ec59007_1931_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_489 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_489 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_489 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p))) (@LE.le Real Real.instLE (ec59007_1931_1_489 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1931_1_489 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_500 p).2

private theorem ec59007_1931_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_403 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1931_1_403 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1931_1_68 p) ec59007_1931_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec59007_1931_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_525 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_525 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1931_1_525 p)

private theorem ec59007_1931_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_1931_1_379 (ec59007_1931_1_318 p)) (ec59007_1931_1_318 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_1931_1_379 (ec59007_1931_1_318 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_1931_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484

private theorem ec59007_1931_1_539 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484

private theorem ec59007_1931_1_540 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 ec59007_1931_1_129 ec59007_1931_1_484 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484

private theorem ec59007_1931_1_541 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484

private theorem ec59007_1931_1_544 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_537 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1931_1_537

private theorem ec59007_1931_1_545 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_537 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_537 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1931_1_537

private theorem ec59007_1931_1_546 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1931_1_537

private theorem ec59007_1931_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_365 p) ec59007_1931_1_371) (ec59007_1931_1_365 p) Bool.false (nat_lit 300) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec59007_1931_1_365 p) ec59007_1931_1_371 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 300))

private theorem ec59007_1931_1_555 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521 ec59007_1931_1_82 ec59007_1931_1_521 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521

private theorem ec59007_1931_1_556 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521

private theorem ec59007_1931_1_558 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_82 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521

private theorem ec59007_1931_1_560 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_559 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_559 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1931_1_559

private theorem ec59007_1931_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_554 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_554 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1931_1_554 p)

private theorem ec59007_1931_1_564 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_559 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_559 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1931_1_559

private theorem ec59007_1931_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_571 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_571 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_571 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (@LE.le Real Real.instLE (ec59007_1931_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1931_1_571 p)

private theorem ec59007_1931_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_400 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_437 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_400 p) → @LT.lt Real Real.instLT (ec59007_1931_1_437 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_437 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_1931_1_437 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_400 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_437 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_400 p) → @LE.le Real Real.instLE (ec59007_1931_1_437 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_437 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1931_1_437 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_400 p) → @LE.le Real Real.instLE (ec59007_1931_1_400 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_437 p) → @LE.le Real Real.instLE (ec59007_1931_1_437 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_437 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_437 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1931_1_400 p) (ec59007_1931_1_437 p)

private theorem ec59007_1931_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_571 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_578 p).1

private theorem ec59007_1931_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_571 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_571 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p))) (@LE.le Real Real.instLE (ec59007_1931_1_571 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1931_1_571 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_578 p).2

private theorem ec59007_1931_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_587 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_587 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec59007_1931_1_587 p)

private theorem ec59007_1931_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_414 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1931_1_414 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1931_1_39 p) (ec59007_1931_1_421 p)

private theorem ec59007_1931_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_61 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)

private theorem ec59007_1931_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) ec59007_1931_1_61 (ec59007_1931_1_574 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)

private theorem ec59007_1931_1_620 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557

private theorem ec59007_1931_1_621 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_180 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557

private theorem ec59007_1931_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_61 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)

private theorem ec59007_1931_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 ec59007_1931_1_180 ec59007_1931_1_557 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557

private theorem ec59007_1931_1_625 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_180 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557

private theorem ec59007_1931_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_626 p)

private theorem ec59007_1931_1_628 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1931_1_615

private theorem ec59007_1931_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_626 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1931_1_626 p)

private theorem ec59007_1931_1_630 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1931_1_615

private theorem ec59007_1931_1_631 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_615

private theorem ec59007_1931_1_632 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_615

private theorem ec59007_1931_1_633 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1931_1_615

private theorem ec59007_1931_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_405 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1931_1_405 p) (ec59007_1931_1_68 p) (ec59007_1931_1_14 p) (ec59007_1931_1_418 p)

private theorem ec59007_1931_1_636 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575

private theorem ec59007_1931_1_639 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576 d t :=
  ec59007_1931_1_211 ec59007_1931_1_576

private theorem ec59007_1931_1_641 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_123 d) :=
  ec59007_1931_1_204 ec59007_1931_1_576

private theorem ec59007_1931_1_642 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575

private theorem ec59007_1931_1_647 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 ec59007_1931_1_134 ec59007_1931_1_575 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575

private theorem ec59007_1931_1_649 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_134 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575

private theorem ec59007_1931_1_650 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_123 d) :=
  ec59007_1931_1_205 ec59007_1931_1_576

private theorem ec59007_1931_1_651 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576 ec59007_1931_1_123 ec59007_1931_1_576 :=
  ec59007_1931_1_185 ec59007_1931_1_576

private theorem ec59007_1931_1_652 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_644 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_644 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1931_1_644

private theorem ec59007_1931_1_653 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_644 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_644 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1931_1_644

private theorem ec59007_1931_1_654 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_648 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_648 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1931_1_648

private theorem ec59007_1931_1_655 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1931_1_648

private theorem ec59007_1931_1_656 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_648 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1931_1_648

private theorem ec59007_1931_1_659 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596

private theorem ec59007_1931_1_660 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596 ec59007_1931_1_90 ec59007_1931_1_596 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596

private theorem ec59007_1931_1_662 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596

private theorem ec59007_1931_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_381 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1931_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec59007_1931_1_447 p)

private theorem ec59007_1931_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_101 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_151 (ec59007_1931_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_1931_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec59007_1931_1_151 ec59007_1931_1_99 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec59007_1931_1_69))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec59007_1931_1_69 (ec59007_1931_1_31 p) (OAI.NumberTheory.ABC.Scale.mstar_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1

private theorem ec59007_1931_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_122 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p)

private theorem ec59007_1931_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) ec59007_1931_1_122 (ec59007_1931_1_614 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p)

private theorem ec59007_1931_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p)

private theorem ec59007_1931_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_122 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p)

private theorem ec59007_1931_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_669 p)

private theorem ec59007_1931_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_669 p)

private theorem ec59007_1931_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_669 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_669 p)

private theorem ec59007_1931_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_626 p) ec59007_1931_1_260 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_626 p) (Nat.mul (Nat.succ n) ec59007_1931_1_260) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_626 p) ec59007_1931_1_260

private theorem ec59007_1931_1_697 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1931_1_514) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_1931_1_514 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_1931_1_472

private theorem ec59007_1931_1_706 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_99) ec59007_1931_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_99)) (Nat.mul n ec59007_1931_1_247) :=
  ec59007_1931_1_630 ec59007_1931_1_99 ec59007_1931_1_247

private theorem ec59007_1931_1_710 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684 ec59007_1931_1_142 ec59007_1931_1_684 :=
  ec59007_1931_1_173 ec59007_1931_1_684

private theorem ec59007_1931_1_711 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_142 d) :=
  ec59007_1931_1_172 ec59007_1931_1_684

private theorem ec59007_1931_1_712 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684 d t :=
  ec59007_1931_1_188 ec59007_1931_1_684

private theorem ec59007_1931_1_714 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_142 d) :=
  ec59007_1931_1_174 ec59007_1931_1_684

private theorem ec59007_1931_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_253 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 (ec59007_1931_1_664 p)

private theorem ec59007_1931_1_717 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_713 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_713 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1931_1_713

private theorem ec59007_1931_1_721 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_713 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1931_1_713 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1931_1_713

private theorem ec59007_1931_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p) ec59007_1931_1_142 (ec59007_1931_1_693 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_173 (ec59007_1931_1_693 p)

private theorem ec59007_1931_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_188 (ec59007_1931_1_693 p)

private theorem ec59007_1931_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_142 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_174 (ec59007_1931_1_693 p)

private theorem ec59007_1931_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_142 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_172 (ec59007_1931_1_693 p)

private theorem ec59007_1931_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_737 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_737 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_737 p)

private theorem ec59007_1931_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_737 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_737 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_737 p)

private theorem ec59007_1931_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_626 p) ec59007_1931_1_317 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_626 p) ec59007_1931_1_380 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_626 p) (Nat.add ec59007_1931_1_317 ec59007_1931_1_380) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_626 p) ec59007_1931_1_317 ec59007_1931_1_380

private theorem ec59007_1931_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p)

private theorem ec59007_1931_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_194 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p)

private theorem ec59007_1931_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_194 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p)

private theorem ec59007_1931_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) ec59007_1931_1_194 (ec59007_1931_1_745 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p)

private theorem ec59007_1931_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_798 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_798 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_798 p)

private theorem ec59007_1931_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_798 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_798 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_798 p)

private theorem ec59007_1931_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_798 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_798 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_798 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_798 p)

private theorem ec59007_1931_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_798 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_798 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_798 p)

private theorem ec59007_1931_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_747 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1931_1_66 p) (ec59007_1931_1_747 p) (ec59007_1931_1_92 p)

private theorem ec59007_1931_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p) ec59007_1931_1_123 (ec59007_1931_1_764 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_185 (ec59007_1931_1_764 p)

private theorem ec59007_1931_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_204 (ec59007_1931_1_764 p)

private theorem ec59007_1931_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_211 (ec59007_1931_1_764 p)

private theorem ec59007_1931_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_205 (ec59007_1931_1_764 p)

private theorem ec59007_1931_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_817 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_817 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_817 p)

private theorem ec59007_1931_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_817 p)

private theorem ec59007_1931_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_817 p)

private theorem ec59007_1931_1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)

private theorem ec59007_1931_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) ec59007_1931_1_178 (ec59007_1931_1_778 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)

private theorem ec59007_1931_1_847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_178 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)

private theorem ec59007_1931_1_848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_178 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)

private theorem ec59007_1931_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_846 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_846 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_846 p)

private theorem ec59007_1931_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_846 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_846 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_846 p)

private theorem ec59007_1931_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_846 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_846 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_846 p)

private theorem ec59007_1931_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_846 p)

private theorem ec59007_1931_1_857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_846 p)

private theorem ec59007_1931_1_881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_205 (ec59007_1931_1_833 p)

private theorem ec59007_1931_1_885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_204 (ec59007_1931_1_833 p)

private theorem ec59007_1931_1_892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p) ec59007_1931_1_123 (ec59007_1931_1_833 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_185 (ec59007_1931_1_833 p)

private theorem ec59007_1931_1_893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_211 (ec59007_1931_1_833 p)

private theorem ec59007_1931_1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_887 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_887 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_887 p)

private theorem ec59007_1931_1_909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec59007_1931_1_99 (ec59007_1931_1_867 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_99 (ec59007_1931_1_867 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec59007_1931_1_99 (ec59007_1931_1_867 p)

private theorem ec59007_1931_1_918 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 ec59007_1931_1_80 ec59007_1931_1_382 :=
  ec59007_1931_1_541 ec59007_1931_1_80 ec59007_1931_1_52 ec59007_1931_1_382 ec59007_1931_1_540

private theorem ec59007_1931_1_945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_936 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_936 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_936 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_936 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_936 p) → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1931_1_936 p)

private theorem ec59007_1931_1_948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_381 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec59007_1931_1_278 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_414 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1931_1_421 p) (ec59007_1931_1_39 p))) (ec59007_1931_1_447 p)

private theorem ec59007_1931_1_958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_211 (ec59007_1931_1_921 p)

private theorem ec59007_1931_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_205 (ec59007_1931_1_921 p)

private theorem ec59007_1931_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_204 (ec59007_1931_1_921 p)

private theorem ec59007_1931_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p) ec59007_1931_1_123 (ec59007_1931_1_921 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_185 (ec59007_1931_1_921 p)

private theorem ec59007_1931_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_963 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_963 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_963 p)

private theorem ec59007_1931_1_971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_963 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_963 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_963 p)

private theorem ec59007_1931_1_985 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521 ec59007_1931_1_38 ec59007_1931_1_225 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521 ec59007_1931_1_38 ec59007_1931_1_391 ec59007_1931_1_225 ec59007_1931_1_555

private theorem ec59007_1931_1_1001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1931_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_280 p).1 (ec59007_1931_1_948 p)

private theorem ec59007_1931_1_1016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_318 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1931_1_318 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_936 p) → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1931_1_318 p) → @LE.le Real Real.instLE (ec59007_1931_1_318 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_318 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_318 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_318 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_945 p (ec59007_1931_1_318 p)).2.2.2.2.2.2

private theorem ec59007_1931_1_1021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_1931_1_573 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec59007_1931_1_508 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1931_1_573 p) (ec59007_1931_1_508 p) Bool.false (nat_lit 1) (nat_lit 0) (ec59007_1931_1_137 (ec59007_1931_1_508 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec59007_1931_1_1025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_204 (ec59007_1931_1_991 p)

private theorem ec59007_1931_1_1026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p) ec59007_1931_1_123 (ec59007_1931_1_991 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_185 (ec59007_1931_1_991 p)

private theorem ec59007_1931_1_1027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_211 (ec59007_1931_1_991 p)

private theorem ec59007_1931_1_1028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_205 (ec59007_1931_1_991 p)

private theorem ec59007_1931_1_1033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1030 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1030 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_1030 p)

private theorem ec59007_1931_1_1054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_101 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_1931_1_489 p) (ec59007_1931_1_101 p) Bool.false (nat_lit 2) (nat_lit 1) (ec59007_1931_1_486 p) ((by decide +kernel))).1 (ec59007_1931_1_668 p)

private theorem ec59007_1931_1_1085 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 ec59007_1931_1_141 ec59007_1931_1_481 :=
  ec59007_1931_1_620 ec59007_1931_1_141 ec59007_1931_1_48 ec59007_1931_1_481 ec59007_1931_1_624

private theorem ec59007_1931_1_1090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)) (ec59007_1931_1_101 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_61 ec59007_1931_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_617 p ec59007_1931_1_19 (ec59007_1931_1_101 p) (ec59007_1931_1_520 p) (ec59007_1931_1_618 p)

private theorem ec59007_1931_1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) ec59007_1931_1_19 (ec59007_1931_1_520 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) ec59007_1931_1_19 (ec59007_1931_1_101 p) (ec59007_1931_1_520 p) (ec59007_1931_1_618 p)

private theorem ec59007_1931_1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_378 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_131 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1931_1_378 p) (ec59007_1931_1_131 p) (OAI.NumberTheory.ABC.Effective.Params.primes_card_q842 p) (ec59007_1931_1_1001 p)

private theorem ec59007_1931_1_1101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576 ec59007_1931_1_81 ec59007_1931_1_523 :=
  ec59007_1931_1_639 ec59007_1931_1_81 ec59007_1931_1_48 ec59007_1931_1_523 ec59007_1931_1_651

private theorem ec59007_1931_1_1102 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 ec59007_1931_1_88 ec59007_1931_1_518 :=
  ec59007_1931_1_642 ec59007_1931_1_88 ec59007_1931_1_52 ec59007_1931_1_518 ec59007_1931_1_647

private theorem ec59007_1931_1_1118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 ec59007_1931_1_33 ec59007_1931_1_250 :=
  ec59007_1931_1_541 ec59007_1931_1_33 ec59007_1931_1_50 ec59007_1931_1_250 ec59007_1931_1_918

private theorem ec59007_1931_1_1121 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596 ec59007_1931_1_7 ec59007_1931_1_246 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596 ec59007_1931_1_7 ec59007_1931_1_514 ec59007_1931_1_246 ec59007_1931_1_660

private theorem ec59007_1931_1_1151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) ec59007_1931_1_87 (ec59007_1931_1_535 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_674 p ec59007_1931_1_87 (ec59007_1931_1_119 p) (ec59007_1931_1_535 p) (ec59007_1931_1_673 p)

private theorem ec59007_1931_1_1165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_367 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1931_1_71 p) (ec59007_1931_1_367 p) (ec59007_1931_1_57 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_320 p ec59007_1931_1_72) (ec59007_1931_1_71 p) ((ec59007_1931_1_54 p ec59007_1931_1_72 ((by decide +kernel))).2.1 (ec59007_1931_1_948 p)) (ec59007_1931_1_53 p).1)

private theorem ec59007_1931_1_1194 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684 ec59007_1931_1_85 ec59007_1931_1_387 :=
  ec59007_1931_1_712 ec59007_1931_1_85 ec59007_1931_1_526 ec59007_1931_1_387 ec59007_1931_1_710

private theorem ec59007_1931_1_1207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_508 p) (ec59007_1931_1_573 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1931_1_573 p) (ec59007_1931_1_508 p) (ec59007_1931_1_1021 p)

private theorem ec59007_1931_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_573 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1931_1_573 p) (ec59007_1931_1_508 p) (ec59007_1931_1_1021 p)

private theorem ec59007_1931_1_1217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p) ec59007_1931_1_85 (ec59007_1931_1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_735 p ec59007_1931_1_85 ec59007_1931_1_526 (ec59007_1931_1_408 p) (ec59007_1931_1_731 p)

private theorem ec59007_1931_1_1255 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 ec59007_1931_1_60 ec59007_1931_1_390 :=
  ec59007_1931_1_620 ec59007_1931_1_60 ec59007_1931_1_50 ec59007_1931_1_390 ec59007_1931_1_1085

private theorem ec59007_1931_1_1274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_61 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_622 p (nat_lit 1) (ec59007_1931_1_489 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1931_1_1091 p)

private theorem ec59007_1931_1_1283 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 ec59007_1931_1_576 ec59007_1931_1_35 ec59007_1931_1_258 :=
  ec59007_1931_1_639 ec59007_1931_1_35 ec59007_1931_1_391 ec59007_1931_1_258 ec59007_1931_1_1101

private theorem ec59007_1931_1_1284 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 ec59007_1931_1_18 ec59007_1931_1_264 :=
  ec59007_1931_1_642 ec59007_1931_1_18 ec59007_1931_1_391 ec59007_1931_1_264 ec59007_1931_1_1102

private theorem ec59007_1931_1_1286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) ec59007_1931_1_127 (ec59007_1931_1_683 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_800 p ec59007_1931_1_127 ec59007_1931_1_48 (ec59007_1931_1_683 p) (ec59007_1931_1_806 p)

private theorem ec59007_1931_1_1294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p) ec59007_1931_1_81 ec59007_1931_1_428 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_820 p ec59007_1931_1_81 (ec59007_1931_1_599 p) ec59007_1931_1_428 (ec59007_1931_1_816 p)

private theorem ec59007_1931_1_1301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) ec59007_1931_1_139 ec59007_1931_1_597 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_844 p ec59007_1931_1_139 (ec59007_1931_1_422 p) ec59007_1931_1_597 (ec59007_1931_1_845 p)

private theorem ec59007_1931_1_1310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) ec59007_1931_1_21 ec59007_1931_1_240 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_674 p ec59007_1931_1_21 (ec59007_1931_1_422 p) ec59007_1931_1_240 (ec59007_1931_1_1151 p)

private theorem ec59007_1931_1_1326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p) ec59007_1931_1_81 (ec59007_1931_1_605 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_893 p ec59007_1931_1_81 (ec59007_1931_1_503 p) (ec59007_1931_1_605 p) (ec59007_1931_1_892 p)

private theorem ec59007_1931_1_1331 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 ec59007_1931_1_684 ec59007_1931_1_8 ec59007_1931_1_265 :=
  ec59007_1931_1_712 ec59007_1931_1_8 ec59007_1931_1_49 ec59007_1931_1_265 ec59007_1931_1_1194

private theorem ec59007_1931_1_1336 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 ec59007_1931_1_29 ec59007_1931_1_262 :=
  ec59007_1931_1_620 ec59007_1931_1_29 ec59007_1931_1_49 ec59007_1931_1_262 ec59007_1931_1_1255

private theorem ec59007_1931_1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p) ec59007_1931_1_74 (ec59007_1931_1_1332 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p)

private theorem ec59007_1931_1_1344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_74 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p)

private theorem ec59007_1931_1_1345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_74 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p)

private theorem ec59007_1931_1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1931_1_142 (ec59007_1931_1_693 p) ec59007_1931_1_8 ec59007_1931_1_265 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_735 p ec59007_1931_1_8 (ec59007_1931_1_119 p) ec59007_1931_1_265 (ec59007_1931_1_1217 p)

private theorem ec59007_1931_1_1388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p) ec59007_1931_1_81 (ec59007_1931_1_605 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_958 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_605 p) (ec59007_1931_1_968 p)

private theorem ec59007_1931_1_1413 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_180 (nat_lit 1)) :=
  ec59007_1931_1_625 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_1931_1_1336

private theorem ec59007_1931_1_1419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_764 p) ec59007_1931_1_35 ec59007_1931_1_258 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_820 p ec59007_1931_1_35 ec59007_1931_1_159 ec59007_1931_1_258 (ec59007_1931_1_1294 p)

private theorem ec59007_1931_1_1424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p) ec59007_1931_1_81 (ec59007_1931_1_691 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1027 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_691 p) (ec59007_1931_1_1026 p)

private theorem ec59007_1931_1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) ec59007_1931_1_76 (ec59007_1931_1_586 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_800 p ec59007_1931_1_76 (ec59007_1931_1_162 p) (ec59007_1931_1_586 p) (ec59007_1931_1_1286 p)

private theorem ec59007_1931_1_1436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) ec59007_1931_1_79 ec59007_1931_1_424 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_844 p ec59007_1931_1_79 ec59007_1931_1_391 ec59007_1931_1_424 (ec59007_1931_1_1301 p)

private theorem ec59007_1931_1_1449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_833 p) ec59007_1931_1_35 ec59007_1931_1_258 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_893 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1326 p)

private theorem ec59007_1931_1_1463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_921 p) ec59007_1931_1_35 ec59007_1931_1_258 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_958 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1388 p)

private theorem ec59007_1931_1_1470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) ec59007_1931_1_36 ec59007_1931_1_259 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_844 p ec59007_1931_1_36 ec59007_1931_1_159 ec59007_1931_1_259 (ec59007_1931_1_1436 p)

private theorem ec59007_1931_1_1471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) ec59007_1931_1_9 ec59007_1931_1_237 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_800 p ec59007_1931_1_9 (ec59007_1931_1_503 p) ec59007_1931_1_237 (ec59007_1931_1_1429 p)

private theorem ec59007_1931_1_1484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1931_1_123 (ec59007_1931_1_991 p) ec59007_1931_1_35 ec59007_1931_1_258 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1027 p ec59007_1931_1_35 (ec59007_1931_1_599 p) ec59007_1931_1_258 (ec59007_1931_1_1424 p)

private theorem ec59007_1931_1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p)) ec59007_1931_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_178 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_848 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_1931_1_1470 p)

private theorem ec59007_1931_1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_626 p) (Nat.add ec59007_1931_1_220 ec59007_1931_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_626 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_101 p)) (ec59007_1931_1_489 p) ec59007_1931_1_220 ec59007_1931_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_626 p) (ec59007_1931_1_101 p) ec59007_1931_1_203 (nat_lit 2) (ec59007_1931_1_622 p ec59007_1931_1_19 (ec59007_1931_1_101 p) (ec59007_1931_1_520 p) (ec59007_1931_1_618 p))) (ec59007_1931_1_617 p (nat_lit 1) (ec59007_1931_1_489 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_1931_1_1091 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1931_1_489 p) (ec59007_1931_1_101 p) Bool.false (nat_lit 2) (nat_lit 0) (ec59007_1931_1_486 p))

private theorem ec59007_1931_1_1532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p) ec59007_1931_1_34 (ec59007_1931_1_1056 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p) ec59007_1931_1_34 (ec59007_1931_1_1099 p) (ec59007_1931_1_1056 p) (ec59007_1931_1_1343 p)

private theorem ec59007_1931_1_1578 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_514 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_1931_1_90 ec59007_1931_1_596 (Nat.add ec59007_1931_1_275 ec59007_1931_1_376) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_514 (nat_lit 0) (ec59007_1931_1_93 ec59007_1931_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_1931_1_663) (ec59007_1931_1_662 ec59007_1931_1_7 ec59007_1931_1_514 ec59007_1931_1_246 ec59007_1931_1_660) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_663 ec59007_1931_1_275 ec59007_1931_1_376 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1931_1_663 ec59007_1931_1_213 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_663 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_1931_1_663) (ec59007_1931_1_659 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1931_1_1121) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_1931_1_99) ec59007_1931_1_514 ec59007_1931_1_179 ec59007_1931_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1931_1_663 ec59007_1931_1_99 ec59007_1931_1_121 (nat_lit 10000000000) (ec59007_1931_1_662 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1931_1_1121)) (ec59007_1931_1_659 ec59007_1931_1_7 ec59007_1931_1_514 ec59007_1931_1_246 ec59007_1931_1_660) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_1931_1_514 ec59007_1931_1_99 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_1931_1_472)))

private theorem ec59007_1931_1_1580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_1931_1_514) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_73 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_1931_1_514 (ec59007_1931_1_73 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_1931_1_1578

private theorem ec59007_1931_1_1581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_73 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_514 (ec59007_1931_1_73 p) ec59007_1931_1_1578 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_1931_1_1583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_686 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_612 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1931_1_686 p) (ec59007_1931_1_612 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1931_1_400 p) (ec59007_1931_1_525 p) (ec59007_1931_1_437 p) (ec59007_1931_1_686 p) (ec59007_1931_1_612 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_1931_1_475 p (ec59007_1931_1_525 p)) (ec59007_1931_1_686 p) (ec59007_1931_1_756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1931_1_400 p) (ec59007_1931_1_525 p) (ec59007_1931_1_509 p) (ec59007_1931_1_594 p) (ec59007_1931_1_756 p) (ec59007_1931_1_417 p) (ec59007_1931_1_528 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_1931_1_400 p) ec59007_1931_1_99 (ec59007_1931_1_594 p) (ec59007_1931_1_594 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_1931_1_594 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1931_1_525 p) (ec59007_1931_1_400 p) (ec59007_1931_1_594 p) (ec59007_1931_1_509 p) (ec59007_1931_1_756 p) (ec59007_1931_1_528 p) (ec59007_1931_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_1931_1_400 p) (ec59007_1931_1_594 p) ec59007_1931_1_99 (ec59007_1931_1_594 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_1931_1_594 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1931_1_612 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1931_1_525 p) (ec59007_1931_1_437 p) Bool.false (nat_lit 1) (nat_lit 0) (ec59007_1931_1_137 (ec59007_1931_1_437 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))

private theorem ec59007_1931_1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_400 p) (ec59007_1931_1_437 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_437 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1931_1_581 p).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_1931_1_581 p).1 ((ec59007_1931_1_341 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_405 p) (ec59007_1931_1_68 p) (ec59007_1931_1_418 p) (ec59007_1931_1_14 p))) ((ec59007_1931_1_425 p).2.1 ((ec59007_1931_1_342 p).1 (ec59007_1931_1_1581 p))))

private theorem ec59007_1931_1_1618 :
    @LT.lt Real Real.instLT ec59007_1931_1_156 ec59007_1931_1_103 :=
  ec59007_1931_1_177 ec59007_1931_1_576 (Nat.add ec59007_1931_1_443 ec59007_1931_1_464) ec59007_1931_1_156 ec59007_1931_1_103 ec59007_1931_1_241 ec59007_1931_1_327 (ec59007_1931_1_652 ec59007_1931_1_99 ec59007_1931_1_200 (nat_lit 69) (ec59007_1931_1_641 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_1931_1_1283)) (ec59007_1931_1_653 ec59007_1931_1_48 ec59007_1931_1_290 (nat_lit 100) (ec59007_1931_1_650 ec59007_1931_1_81 ec59007_1931_1_48 ec59007_1931_1_523 ec59007_1931_1_651)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_644 ec59007_1931_1_443 ec59007_1931_1_464 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_644 ec59007_1931_1_156 ec59007_1931_1_409 ec59007_1931_1_224 ec59007_1931_1_287 (ec59007_1931_1_653 ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_650 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_1931_1_1283)) (ec59007_1931_1_652 ec59007_1931_1_391 ec59007_1931_1_229 (nat_lit 100) (ec59007_1931_1_641 ec59007_1931_1_35 ec59007_1931_1_391 ec59007_1931_1_258 ec59007_1931_1_1101)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1931_1_644 ec59007_1931_1_435 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_644 ec59007_1931_1_391 ec59007_1931_1_48 ec59007_1931_1_231 ec59007_1931_1_282 (ec59007_1931_1_650 ec59007_1931_1_35 ec59007_1931_1_391 ec59007_1931_1_258 ec59007_1931_1_1101) (ec59007_1931_1_641 ec59007_1931_1_81 ec59007_1931_1_48 ec59007_1931_1_523 ec59007_1931_1_651) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))

private theorem ec59007_1931_1_1638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_707 (ec59007_1931_1_1636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)

private theorem ec59007_1931_1_1639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)

private theorem ec59007_1931_1_1640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)

private theorem ec59007_1931_1_1642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242869432) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242869432) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242869432) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)

private theorem ec59007_1931_1_1643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1931_1_1641 p)

private theorem ec59007_1931_1_1654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_99) ec59007_1931_1_726 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_99)) (Nat.mul n ec59007_1931_1_726) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p ec59007_1931_1_99 ec59007_1931_1_726

private theorem ec59007_1931_1_1691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_700 (ec59007_1931_1_1621 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_700 (ec59007_1931_1_343 p) (ec59007_1931_1_1621 p) (ec59007_1931_1_1638 p)

private theorem ec59007_1931_1_1693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 (Nat.add ec59007_1931_1_513 ec59007_1931_1_788) (Bool.or Bool.true Bool.true) :=
  ec59007_1931_1_632 ec59007_1931_1_513 ec59007_1931_1_788 Bool.true Bool.true (ec59007_1931_1_633 ec59007_1931_1_498 Bool.true (nat_lit 12799) (ec59007_1931_1_631 ec59007_1931_1_156 ec59007_1931_1_103 ec59007_1931_1_281 ec59007_1931_1_372 (ec59007_1931_1_706 (nat_lit 69) ec59007_1931_1_1413) (ec59007_1931_1_628 ec59007_1931_1_48 ec59007_1931_1_355 (nat_lit 100) (ec59007_1931_1_621 ec59007_1931_1_141 ec59007_1931_1_48 ec59007_1931_1_481 ec59007_1931_1_624)) ec59007_1931_1_1618)) (ec59007_1931_1_632 ec59007_1931_1_499 ec59007_1931_1_601 Bool.true Bool.false (ec59007_1931_1_633 ec59007_1931_1_482 Bool.true (nat_lit 99) (ec59007_1931_1_631 ec59007_1931_1_145 ec59007_1931_1_102 ec59007_1931_1_301 ec59007_1931_1_362 (ec59007_1931_1_706 (nat_lit 20493) ec59007_1931_1_1413) (ec59007_1931_1_628 ec59007_1931_1_50 ec59007_1931_1_330 (nat_lit 1280) (ec59007_1931_1_621 ec59007_1931_1_60 ec59007_1931_1_50 ec59007_1931_1_390 ec59007_1931_1_1085)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 (Nat.add ec59007_1931_1_476 ec59007_1931_1_478) ec59007_1931_1_145 ec59007_1931_1_102 (Nat.mul (nat_lit 20493) ec59007_1931_1_209) (Nat.mul (nat_lit 1280) ec59007_1931_1_266) (ec59007_1931_1_544 ec59007_1931_1_99 ec59007_1931_1_209 (nat_lit 20493) (ec59007_1931_1_534 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_1931_1_1118)) (ec59007_1931_1_546 ec59007_1931_1_50 ec59007_1931_1_266 (nat_lit 1280) (ec59007_1931_1_539 ec59007_1931_1_33 ec59007_1931_1_50 ec59007_1931_1_250 ec59007_1931_1_918)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_537 ec59007_1931_1_476 ec59007_1931_1_478 Bool.true Bool.false (ec59007_1931_1_545 ec59007_1931_1_451 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_537 ec59007_1931_1_145 ec59007_1931_1_112 ec59007_1931_1_234 ec59007_1931_1_337 (ec59007_1931_1_546 ec59007_1931_1_99 ec59007_1931_1_193 (nat_lit 20493) (ec59007_1931_1_539 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_1931_1_1118)) (ec59007_1931_1_544 ec59007_1931_1_52 ec59007_1931_1_294 (nat_lit 12800) (ec59007_1931_1_534 ec59007_1931_1_80 ec59007_1931_1_52 ec59007_1931_1_382 ec59007_1931_1_540)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 (Nat.add ec59007_1931_1_467 ec59007_1931_1_491) ec59007_1931_1_145 ec59007_1931_1_112 (Nat.mul (nat_lit 20493) ec59007_1931_1_198) (Nat.mul (nat_lit 12800) ec59007_1931_1_292) (ec59007_1931_1_656 ec59007_1931_1_99 ec59007_1931_1_198 (nat_lit 20493) (ec59007_1931_1_649 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_1931_1_1284)) (ec59007_1931_1_655 ec59007_1931_1_52 ec59007_1931_1_292 (nat_lit 12800) (ec59007_1931_1_636 ec59007_1931_1_88 ec59007_1931_1_52 ec59007_1931_1_518 ec59007_1931_1_647)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_648 ec59007_1931_1_467 ec59007_1931_1_491 Bool.true Bool.false (ec59007_1931_1_654 ec59007_1931_1_440 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_648 ec59007_1931_1_156 ec59007_1931_1_409 ec59007_1931_1_261 ec59007_1931_1_285 (ec59007_1931_1_655 ec59007_1931_1_99 ec59007_1931_1_183 (nat_lit 69) (ec59007_1931_1_636 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_1931_1_1284)) (ec59007_1931_1_656 ec59007_1931_1_391 ec59007_1931_1_251 (nat_lit 100) (ec59007_1931_1_649 ec59007_1931_1_18 ec59007_1931_1_391 ec59007_1931_1_264 ec59007_1931_1_1102)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_1931_1_654 ec59007_1931_1_473 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_1931_1_648 ec59007_1931_1_416 ec59007_1931_1_98 ec59007_1931_1_309 ec59007_1931_1_339 (ec59007_1931_1_655 ec59007_1931_1_391 ec59007_1931_1_228 (nat_lit 594) (ec59007_1931_1_636 ec59007_1931_1_18 ec59007_1931_1_391 ec59007_1931_1_264 ec59007_1931_1_1102)) (ec59007_1931_1_656 ec59007_1931_1_52 ec59007_1931_1_308 (nat_lit 256) (ec59007_1931_1_649 ec59007_1931_1_88 ec59007_1931_1_52 ec59007_1931_1_518 ec59007_1931_1_647)) ec59007_1931_1_279)))))) (ec59007_1931_1_545 ec59007_1931_1_459 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_537 ec59007_1931_1_96 ec59007_1931_1_50 ec59007_1931_1_335 ec59007_1931_1_236 (ec59007_1931_1_546 ec59007_1931_1_52 ec59007_1931_1_289 (nat_lit 10) (ec59007_1931_1_539 ec59007_1931_1_80 ec59007_1931_1_52 ec59007_1931_1_382 ec59007_1931_1_540)) (ec59007_1931_1_534 ec59007_1931_1_33 ec59007_1931_1_50 ec59007_1931_1_250 ec59007_1931_1_918) ec59007_1931_1_146)))))) (ec59007_1931_1_633 ec59007_1931_1_582 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_615 ec59007_1931_1_222 ec59007_1931_1_49 ec59007_1931_1_511 ec59007_1931_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_1931_1_615 ec59007_1931_1_108 ec59007_1931_1_50 ec59007_1931_1_377 ec59007_1931_1_328 (ec59007_1931_1_630 ec59007_1931_1_48 ec59007_1931_1_352 (nat_lit 10) (ec59007_1931_1_625 ec59007_1931_1_141 ec59007_1931_1_48 ec59007_1931_1_481 ec59007_1931_1_624)) (ec59007_1931_1_625 ec59007_1931_1_60 ec59007_1931_1_50 ec59007_1931_1_390 ec59007_1931_1_1085)) (ec59007_1931_1_621 ec59007_1931_1_29 ec59007_1931_1_49 ec59007_1931_1_262 ec59007_1931_1_1255) ec59007_1931_1_272)))

private theorem ec59007_1931_1_1699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_46 ec59007_1931_1_733 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_343 p) ec59007_1931_1_46) (Nat.add ec59007_1931_1_1072 ec59007_1931_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p (ec59007_1931_1_343 p) ec59007_1931_1_46 ec59007_1931_1_1072 ec59007_1931_1_733 (ec59007_1931_1_1639 p ec59007_1931_1_700 (ec59007_1931_1_343 p) (ec59007_1931_1_1621 p) (ec59007_1931_1_1638 p))

private theorem ec59007_1931_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_887 p) (Nat.add ec59007_1931_1_461 ec59007_1931_1_465) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_887 p) ec59007_1931_1_461 ec59007_1931_1_465 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_887 p) ec59007_1931_1_156 (ec59007_1931_1_515 p) ec59007_1931_1_224 ec59007_1931_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_887 p) ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_881 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1449 p))) (ec59007_1931_1_894 p (ec59007_1931_1_503 p) ec59007_1931_1_282 (nat_lit 100) (ec59007_1931_1_885 p ec59007_1931_1_81 (ec59007_1931_1_503 p) (ec59007_1931_1_605 p) (ec59007_1931_1_892 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) (Nat.add ec59007_1931_1_388 ec59007_1931_1_772) ec59007_1931_1_156 (ec59007_1931_1_515 p) (Nat.mul (nat_lit 69) ec59007_1931_1_254) (Nat.mul (nat_lit 100) ec59007_1931_1_299) (ec59007_1931_1_807 p ec59007_1931_1_99 ec59007_1931_1_254 (nat_lit 69) (ec59007_1931_1_805 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec59007_1931_1_1471 p))) (ec59007_1931_1_810 p (ec59007_1931_1_503 p) ec59007_1931_1_299 (nat_lit 100) (ec59007_1931_1_803 p ec59007_1931_1_9 (ec59007_1931_1_503 p) ec59007_1931_1_237 (ec59007_1931_1_1429 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_809 p ec59007_1931_1_388 ec59007_1931_1_772 Bool.false Bool.true (ec59007_1931_1_808 p ec59007_1931_1_360 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_798 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_162 p) (nat_lit 0) ec59007_1931_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_798 p)) (ec59007_1931_1_805 p ec59007_1931_1_76 (ec59007_1931_1_162 p) (ec59007_1931_1_586 p) (ec59007_1931_1_1286 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_159 (ec59007_1931_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_1931_1_99 (ec59007_1931_1_101 p) ((ec59007_1931_1_43 p).2 (ec59007_1931_1_668 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)))) (ec59007_1931_1_809 p ec59007_1931_1_494 ec59007_1931_1_588 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_798 p) ec59007_1931_1_156 ec59007_1931_1_103 ec59007_1931_1_303 ec59007_1931_1_370 (ec59007_1931_1_810 p ec59007_1931_1_99 ec59007_1931_1_252 (nat_lit 69) (ec59007_1931_1_803 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec59007_1931_1_1471 p))) (ec59007_1931_1_807 p ec59007_1931_1_48 ec59007_1931_1_361 (nat_lit 100) (ec59007_1931_1_805 p ec59007_1931_1_127 ec59007_1931_1_48 (ec59007_1931_1_683 p) (ec59007_1931_1_806 p))) ec59007_1931_1_1618) (ec59007_1931_1_808 p ec59007_1931_1_569 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_798 p) (ec59007_1931_1_302 p) (ec59007_1931_1_503 p) ec59007_1931_1_492 ec59007_1931_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1931_1_798 p) (ec59007_1931_1_162 p) ec59007_1931_1_48 ec59007_1931_1_321 ec59007_1931_1_357 (ec59007_1931_1_803 p ec59007_1931_1_76 (ec59007_1931_1_162 p) (ec59007_1931_1_586 p) (ec59007_1931_1_1286 p)) (ec59007_1931_1_803 p ec59007_1931_1_127 ec59007_1931_1_48 (ec59007_1931_1_683 p) (ec59007_1931_1_806 p))) (ec59007_1931_1_805 p ec59007_1931_1_9 (ec59007_1931_1_503 p) ec59007_1931_1_237 (ec59007_1931_1_1429 p)) (ec59007_1931_1_1054 p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_887 p) ec59007_1931_1_444 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_887 p) (ec59007_1931_1_524 p) (ec59007_1931_1_506 p) ec59007_1931_1_231 ec59007_1931_1_290 (ec59007_1931_1_881 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1326 p)) (ec59007_1931_1_881 p ec59007_1931_1_81 (ec59007_1931_1_503 p) (ec59007_1931_1_605 p) (ec59007_1931_1_892 p)) (ec59007_1931_1_504 p)))

private theorem ec59007_1931_1_1701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_271 p) ec59007_1931_1_1167 → @Eq Real (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1075 ec59007_1931_1_1167) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) ec59007_1931_1_1075 ec59007_1931_1_1167 (ec59007_1931_1_1642 p ec59007_1931_1_700 (ec59007_1931_1_343 p) (ec59007_1931_1_1621 p) (ec59007_1931_1_1638 p))

private theorem ec59007_1931_1_1707 :
    @LT.lt Real Real.instLT ec59007_1931_1_160 ec59007_1931_1_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 (Nat.add ec59007_1931_1_513 ec59007_1931_1_788) ec59007_1931_1_160 ec59007_1931_1_109 (Nat.mul (nat_lit 5865) ec59007_1931_1_230) (Nat.mul (nat_lit 256) ec59007_1931_1_296) (ec59007_1931_1_628 ec59007_1931_1_99 ec59007_1931_1_230 (nat_lit 5865) (ec59007_1931_1_621 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_1931_1_1336)) (ec59007_1931_1_630 ec59007_1931_1_49 ec59007_1931_1_296 (nat_lit 256) (ec59007_1931_1_625 ec59007_1931_1_29 ec59007_1931_1_49 ec59007_1931_1_262 ec59007_1931_1_1255)) (nat_lit 499) ((by decide +kernel)) ec59007_1931_1_1693

private theorem ec59007_1931_1_1714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1685 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1688 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1685 ec59007_1931_1_1688

private theorem ec59007_1931_1_1715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688)

private theorem ec59007_1931_1_1716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1685 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1688 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1714 p Bool.true

private theorem ec59007_1931_1_1717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1715 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec59007_1931_1_1718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1685 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1688 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1716 p Bool.true

private theorem ec59007_1931_1_1719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_724 p)) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1717 p (ec59007_1931_1_724 p)

private theorem ec59007_1931_1_1720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_724 p)) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ n) (Nat.add ky (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1719 p (nat_lit 0)

private theorem ec59007_1931_1_1721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_724 p)) (ec59007_1931_1_709 ec59007_1931_1_354) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ n) (Nat.add (ec59007_1931_1_709 ec59007_1931_1_354) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1720 p (ec59007_1931_1_709 ec59007_1931_1_354)

private theorem ec59007_1931_1_1722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 (Nat.add ec59007_1931_1_221 ec59007_1931_1_310) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_713 ec59007_1931_1_160 ec59007_1931_1_109 ec59007_1931_1_221 ec59007_1931_1_310 (ec59007_1931_1_721 ec59007_1931_1_99 ec59007_1931_1_187 (nat_lit 5865) (ec59007_1931_1_711 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_1931_1_1331)) (ec59007_1931_1_717 ec59007_1931_1_49 ec59007_1931_1_245 (nat_lit 256) (ec59007_1931_1_714 ec59007_1931_1_8 ec59007_1931_1_49 ec59007_1931_1_265 ec59007_1931_1_1194)) ec59007_1931_1_1707

private theorem ec59007_1931_1_1723 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 ec59007_1931_1_469 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 (Nat.add ec59007_1931_1_442 ec59007_1931_1_469) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_713 ec59007_1931_1_442 ec59007_1931_1_469 Bool.true Bool.false ec59007_1931_1_1722

private theorem ec59007_1931_1_1727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_530 p) ec59007_1931_1_206 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_833 p) (ec59007_1931_1_468 ec59007_1931_1_465) (ec59007_1931_1_530 p) ec59007_1931_1_206 ec59007_1931_1_287 ec59007_1931_1_241 (ec59007_1931_1_894 p (ec59007_1931_1_524 p) ec59007_1931_1_229 (nat_lit 100) (ec59007_1931_1_885 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1326 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1931_1_887 p) ec59007_1931_1_156 ec59007_1931_1_241 (ec59007_1931_1_894 p ec59007_1931_1_99 ec59007_1931_1_200 (nat_lit 69) (ec59007_1931_1_885 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1449 p)))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_1700 p)

private theorem ec59007_1931_1_1728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_694) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_694 (ec59007_1931_1_877 p) (ec59007_1931_1_1616 p) (ec59007_1931_1_1691 p)

private theorem ec59007_1931_1_1729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_694 (ec59007_1931_1_1616 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_694 (ec59007_1931_1_877 p) (ec59007_1931_1_1616 p) (ec59007_1931_1_1691 p)

private theorem ec59007_1931_1_1730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_877 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_694) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_694 (ec59007_1931_1_877 p) (ec59007_1931_1_1616 p) (ec59007_1931_1_1691 p)

private theorem ec59007_1931_1_1731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 (Nat.add ec59007_1931_1_442 ec59007_1931_1_469) (Bool.or Bool.true Bool.false) :=
  ec59007_1931_1_1723 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1931_1_713 ec59007_1931_1_434 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_713 ec59007_1931_1_49 ec59007_1931_1_526 ec59007_1931_1_248 ec59007_1931_1_313 (ec59007_1931_1_711 ec59007_1931_1_8 ec59007_1931_1_49 ec59007_1931_1_265 ec59007_1931_1_1194) (ec59007_1931_1_714 ec59007_1931_1_85 ec59007_1931_1_526 ec59007_1931_1_387 ec59007_1931_1_710) ec59007_1931_1_697))

private theorem ec59007_1931_1_1732 :
    @LT.lt Real Real.instLT ec59007_1931_1_160 ec59007_1931_1_538 :=
  ec59007_1931_1_167 ec59007_1931_1_684 (Nat.add ec59007_1931_1_442 ec59007_1931_1_469) ec59007_1931_1_160 ec59007_1931_1_538 ec59007_1931_1_235 (Nat.mul (nat_lit 256) ec59007_1931_1_305) (ec59007_1931_1_717 ec59007_1931_1_99 ec59007_1931_1_171 (nat_lit 5865) (ec59007_1931_1_714 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_1931_1_1331)) (ec59007_1931_1_721 ec59007_1931_1_526 ec59007_1931_1_305 (nat_lit 256) (ec59007_1931_1_711 ec59007_1931_1_85 ec59007_1931_1_526 ec59007_1931_1_387 ec59007_1931_1_710)) (nat_lit 0) ((by decide +kernel)) ec59007_1931_1_1731

private theorem ec59007_1931_1_1733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) (Nat.add ec59007_1931_1_298 ec59007_1931_1_224) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_963 p) (ec59007_1931_1_530 p) ec59007_1931_1_206 ec59007_1931_1_298 ec59007_1931_1_224 (ec59007_1931_1_969 p (ec59007_1931_1_524 p) ec59007_1931_1_231 (nat_lit 100) (ec59007_1931_1_965 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1388 p))) (ec59007_1931_1_969 p ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_965 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1463 p))) (ec59007_1931_1_1727 p)

private theorem ec59007_1931_1_1735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) ec59007_1931_1_462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) (Nat.add ec59007_1931_1_433 ec59007_1931_1_462) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_963 p) ec59007_1931_1_433 ec59007_1931_1_462 Bool.true Bool.false (ec59007_1931_1_1733 p)

private theorem ec59007_1931_1_1737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_724 p)) (ec59007_1931_1_709 ec59007_1931_1_354) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ n) (Nat.add (ec59007_1931_1_709 ec59007_1931_1_354) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1721 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1931_1_1641 p))

private theorem ec59007_1931_1_1740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) (Nat.add ec59007_1931_1_221 ec59007_1931_1_338) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_737 p) ec59007_1931_1_160 ec59007_1931_1_538 ec59007_1931_1_221 ec59007_1931_1_338 (ec59007_1931_1_746 p ec59007_1931_1_99 ec59007_1931_1_187 (nat_lit 5865) (ec59007_1931_1_739 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_1931_1_1354 p))) (ec59007_1931_1_748 p ec59007_1931_1_526 ec59007_1931_1_313 (nat_lit 256) (ec59007_1931_1_736 p ec59007_1931_1_85 ec59007_1931_1_526 (ec59007_1931_1_408 p) (ec59007_1931_1_731 p))) ec59007_1931_1_1732

private theorem ec59007_1931_1_1741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) ec59007_1931_1_463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) (Nat.add ec59007_1931_1_453 ec59007_1931_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_737 p) ec59007_1931_1_453 ec59007_1931_1_463 Bool.true Bool.false (ec59007_1931_1_1740 p)

private theorem ec59007_1931_1_1742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) (Nat.add ec59007_1931_1_433 ec59007_1931_1_462) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1735 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_963 p) ec59007_1931_1_441 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_963 p) (ec59007_1931_1_585 p) (ec59007_1931_1_524 p) ec59007_1931_1_290 ec59007_1931_1_229 (ec59007_1931_1_965 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_605 p) (ec59007_1931_1_968 p)) (ec59007_1931_1_967 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1388 p)) (ec59007_1931_1_1211 p)))

private theorem ec59007_1931_1_1743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_740 p) ec59007_1931_1_824 → @Eq Real (ec59007_1931_1_877 p) (ec59007_1931_1_740 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1070 ec59007_1931_1_824) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_877 p) (ec59007_1931_1_740 p) ec59007_1931_1_1070 ec59007_1931_1_824 (ec59007_1931_1_1730 p)

private theorem ec59007_1931_1_1750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_600 p) ec59007_1931_1_206 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_921 p) (Nat.add ec59007_1931_1_433 ec59007_1931_1_462) (ec59007_1931_1_600 p) ec59007_1931_1_206 ec59007_1931_1_336 ec59007_1931_1_241 (ec59007_1931_1_971 p (ec59007_1931_1_585 p) ec59007_1931_1_282 (nat_lit 100) (ec59007_1931_1_967 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_605 p) (ec59007_1931_1_968 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1931_1_963 p) ec59007_1931_1_156 ec59007_1931_1_241 (ec59007_1931_1_971 p ec59007_1931_1_99 ec59007_1931_1_200 (nat_lit 69) (ec59007_1931_1_967 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1463 p)))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_1742 p)

private theorem ec59007_1931_1_1751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) (Nat.add ec59007_1931_1_453 ec59007_1931_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1741 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_737 p) ec59007_1931_1_431 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_737 p) ec59007_1931_1_526 (ec59007_1931_1_119 p) ec59007_1931_1_305 ec59007_1931_1_245 (ec59007_1931_1_739 p ec59007_1931_1_85 ec59007_1931_1_526 (ec59007_1931_1_408 p) (ec59007_1931_1_731 p)) (ec59007_1931_1_736 p ec59007_1931_1_8 (ec59007_1931_1_119 p) ec59007_1931_1_265 (ec59007_1931_1_1217 p)) (ec59007_1931_1_1580 p)))

private theorem ec59007_1931_1_1756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_689) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_689 (ec59007_1931_1_426 p) (ec59007_1931_1_1611 p) (ec59007_1931_1_1729 p)

private theorem ec59007_1931_1_1757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_689) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_689 (ec59007_1931_1_426 p) (ec59007_1931_1_1611 p) (ec59007_1931_1_1729 p)

private theorem ec59007_1931_1_1758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_689 (ec59007_1931_1_1611 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_689 (ec59007_1931_1_426 p) (ec59007_1931_1_1611 p) (ec59007_1931_1_1729 p)

private theorem ec59007_1931_1_1759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_160 (ec59007_1931_1_169 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_167 (ec59007_1931_1_693 p) (Nat.add ec59007_1931_1_453 ec59007_1931_1_463) ec59007_1931_1_160 (ec59007_1931_1_169 p) ec59007_1931_1_235 (Nat.mul (nat_lit 256) ec59007_1931_1_248) (ec59007_1931_1_748 p ec59007_1931_1_99 ec59007_1931_1_171 (nat_lit 5865) (ec59007_1931_1_736 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_1931_1_1354 p))) (ec59007_1931_1_746 p (ec59007_1931_1_119 p) ec59007_1931_1_248 (nat_lit 256) (ec59007_1931_1_739 p ec59007_1931_1_8 (ec59007_1931_1_119 p) ec59007_1931_1_265 (ec59007_1931_1_1217 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_1751 p)

private theorem ec59007_1931_1_1760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1030 p) (Nat.add ec59007_1931_1_327 ec59007_1931_1_224) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_1030 p) (ec59007_1931_1_600 p) ec59007_1931_1_206 ec59007_1931_1_327 ec59007_1931_1_224 (ec59007_1931_1_1033 p (ec59007_1931_1_585 p) ec59007_1931_1_290 (nat_lit 100) (ec59007_1931_1_1028 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_691 p) (ec59007_1931_1_1026 p))) (ec59007_1931_1_1033 p ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_1028 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1484 p))) (ec59007_1931_1_1750 p)

private theorem ec59007_1931_1_1761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1030 p) ec59007_1931_1_466 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1030 p) (Nat.add ec59007_1931_1_460 ec59007_1931_1_466) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_1030 p) ec59007_1931_1_460 ec59007_1931_1_466 Bool.true Bool.false (ec59007_1931_1_1760 p)

private theorem ec59007_1931_1_1762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) (Nat.add ec59007_1931_1_232 ec59007_1931_1_331) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_669 p) ec59007_1931_1_160 (ec59007_1931_1_169 p) ec59007_1931_1_232 ec59007_1931_1_331 (ec59007_1931_1_678 p ec59007_1931_1_99 ec59007_1931_1_189 (nat_lit 5865) (ec59007_1931_1_675 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_1931_1_1310 p))) (ec59007_1931_1_680 p (ec59007_1931_1_119 p) ec59007_1931_1_295 (nat_lit 256) (ec59007_1931_1_671 p ec59007_1931_1_87 (ec59007_1931_1_119 p) (ec59007_1931_1_535 p) (ec59007_1931_1_673 p))) (ec59007_1931_1_1759 p)

private theorem ec59007_1931_1_1763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_1931_1_454) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_679 p ec59007_1931_1_454 Bool.true (nat_lit 299) (ec59007_1931_1_1762 p)

private theorem ec59007_1931_1_1764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) ec59007_1931_1_477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) (Nat.add ec59007_1931_1_479 ec59007_1931_1_477) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_669 p) ec59007_1931_1_479 ec59007_1931_1_477 Bool.true Bool.false (ec59007_1931_1_1763 p)

private theorem ec59007_1931_1_1767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) (Nat.add ec59007_1931_1_479 ec59007_1931_1_477) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1764 p (ec59007_1931_1_679 p ec59007_1931_1_457 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_669 p) (ec59007_1931_1_176 p) (ec59007_1931_1_422 p) ec59007_1931_1_324 ec59007_1931_1_257 (ec59007_1931_1_678 p (ec59007_1931_1_119 p) ec59007_1931_1_306 (nat_lit 300) (ec59007_1931_1_675 p ec59007_1931_1_87 (ec59007_1931_1_119 p) (ec59007_1931_1_535 p) (ec59007_1931_1_673 p))) (ec59007_1931_1_671 p ec59007_1931_1_21 (ec59007_1931_1_422 p) ec59007_1931_1_240 (ec59007_1931_1_1151 p)) (ec59007_1931_1_346 p)))

private theorem ec59007_1931_1_1768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_452 p) ec59007_1931_1_752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_426 p) (ec59007_1931_1_452 p)) (Nat.add ec59007_1931_1_1060 ec59007_1931_1_752) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p (ec59007_1931_1_426 p) (ec59007_1931_1_452 p) ec59007_1931_1_1060 ec59007_1931_1_752 (ec59007_1931_1_1757 p)

private theorem ec59007_1931_1_1769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_168 p) ec59007_1931_1_1064 → @Eq Real (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1066 ec59007_1931_1_1064) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) ec59007_1931_1_1066 ec59007_1931_1_1064 (ec59007_1931_1_1756 p)

private theorem ec59007_1931_1_1771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1030 p) (Nat.add ec59007_1931_1_460 ec59007_1931_1_466) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1761 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_1030 p) ec59007_1931_1_436 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_1030 p) (ec59007_1931_1_592 p) (ec59007_1931_1_599 p) ec59007_1931_1_282 ec59007_1931_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1931_1_1030 p) (ec59007_1931_1_585 p) ec59007_1931_1_282 (ec59007_1931_1_1025 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_691 p) (ec59007_1931_1_1026 p))) (ec59007_1931_1_1025 p ec59007_1931_1_35 (ec59007_1931_1_599 p) ec59007_1931_1_258 (ec59007_1931_1_1424 p)) (ec59007_1931_1_583 p)))

private theorem ec59007_1931_1_1773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_147 (ec59007_1931_1_449 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) (Nat.add ec59007_1931_1_479 ec59007_1931_1_477) ec59007_1931_1_147 (ec59007_1931_1_449 p) (Nat.mul (nat_lit 439875) ec59007_1931_1_202) (Nat.mul (nat_lit 64) ec59007_1931_1_255) (ec59007_1931_1_680 p ec59007_1931_1_99 ec59007_1931_1_202 (nat_lit 439875) (ec59007_1931_1_671 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_1931_1_1310 p))) (ec59007_1931_1_678 p (ec59007_1931_1_422 p) ec59007_1931_1_255 (nat_lit 64) (ec59007_1931_1_675 p ec59007_1931_1_21 (ec59007_1931_1_422 p) ec59007_1931_1_240 (ec59007_1931_1_1151 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_1931_1_1767 p)

private theorem ec59007_1931_1_1777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_300 ec59007_1931_1_368) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_851 p ec59007_1931_1_147 (ec59007_1931_1_449 p) ec59007_1931_1_300 ec59007_1931_1_368 (ec59007_1931_1_849 p ec59007_1931_1_99 ec59007_1931_1_242 (nat_lit 439875) (ec59007_1931_1_847 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_1931_1_1470 p))) (ec59007_1931_1_854 p (ec59007_1931_1_422 p) ec59007_1931_1_359 (nat_lit 64) (ec59007_1931_1_848 p ec59007_1931_1_139 (ec59007_1931_1_422 p) ec59007_1931_1_597 (ec59007_1931_1_845 p))) (ec59007_1931_1_1773 p)

private theorem ec59007_1931_1_1778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_682 (ec59007_1931_1_1607 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_682 (ec59007_1931_1_132 p) (ec59007_1931_1_1607 p) (ec59007_1931_1_1758 p)

private theorem ec59007_1931_1_1779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_682) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_682 (ec59007_1931_1_132 p) (ec59007_1931_1_1607 p) (ec59007_1931_1_1758 p)

private theorem ec59007_1931_1_1780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_682) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_682 (ec59007_1931_1_132 p) (ec59007_1931_1_1607 p) (ec59007_1931_1_1758 p)

private theorem ec59007_1931_1_1781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_1931_1_493) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_857 p ec59007_1931_1_493 Bool.true (nat_lit 9) (ec59007_1931_1_1777 p)

private theorem ec59007_1931_1_1782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_156 (ec59007_1931_1_613 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_991 p) (Nat.add ec59007_1931_1_460 ec59007_1931_1_466) ec59007_1931_1_156 (ec59007_1931_1_613 p) ec59007_1931_1_241 ec59007_1931_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_1030 p) ec59007_1931_1_99 ec59007_1931_1_200 (nat_lit 69) (ec59007_1931_1_1025 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1484 p))) (ec59007_1931_1_1033 p (ec59007_1931_1_599 p) ec59007_1931_1_231 (nat_lit 100) (ec59007_1931_1_1028 p ec59007_1931_1_35 (ec59007_1931_1_599 p) ec59007_1931_1_258 (ec59007_1931_1_1424 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_1771 p)

private theorem ec59007_1931_1_1783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) ec59007_1931_1_345 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_516 ec59007_1931_1_345) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_856 p ec59007_1931_1_516 ec59007_1931_1_345 Bool.true Bool.true (ec59007_1931_1_1781 p)

private theorem ec59007_1931_1_1787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_516 ec59007_1931_1_345) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1783 p (ec59007_1931_1_857 p ec59007_1931_1_291 Bool.true (nat_lit 4370077) (ec59007_1931_1_851 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_846 p)) (ec59007_1931_1_1497 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_1931_1_1788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_224 ec59007_1931_1_336) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_823 p ec59007_1931_1_156 (ec59007_1931_1_613 p) ec59007_1931_1_224 ec59007_1931_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_817 p) ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_822 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1419 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_817 p) (ec59007_1931_1_599 p) ec59007_1931_1_282 (nat_lit 100) (ec59007_1931_1_819 p ec59007_1931_1_81 (ec59007_1931_1_599 p) ec59007_1931_1_428 (ec59007_1931_1_816 p))) (ec59007_1931_1_1782 p)

private theorem ec59007_1931_1_1791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) ec59007_1931_1_319 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_461 ec59007_1931_1_319) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_825 p ec59007_1931_1_461 ec59007_1931_1_319 Bool.true Bool.true (ec59007_1931_1_1788 p)

private theorem ec59007_1931_1_1792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_461 ec59007_1931_1_319) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1791 p (ec59007_1931_1_826 p ec59007_1931_1_238 Bool.true (nat_lit 68) (ec59007_1931_1_823 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_817 p)) (ec59007_1931_1_819 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1419 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_1931_1_1793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_1931_1_132 p)) (Nat.mul (nat_lit 6) ec59007_1931_1_1051) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1649 p (ec59007_1931_1_132 p) ec59007_1931_1_1051 (nat_lit 6) (ec59007_1931_1_1779 p)

private theorem ec59007_1931_1_1794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1931_1_132 p))) (Nat.mul (nat_lit 10000) ec59007_1931_1_1053) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p (ec59007_1931_1_132 p) ec59007_1931_1_1053 (nat_lit 10000) (ec59007_1931_1_1780 p)

private theorem ec59007_1931_1_1795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_344 ec59007_1931_1_548) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_825 p ec59007_1931_1_344 ec59007_1931_1_548 Bool.false Bool.true (ec59007_1931_1_826 p ec59007_1931_1_283 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_817 p) ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_231 (nat_lit 0) (ec59007_1931_1_822 p ec59007_1931_1_35 ec59007_1931_1_159 ec59007_1931_1_258 (ec59007_1931_1_1294 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1931_1_817 p)) ec59007_1931_1_270)) (ec59007_1931_1_1792 p)

private theorem ec59007_1931_1_1799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_159 (ec59007_1931_1_599 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_764 p) (Nat.add ec59007_1931_1_344 ec59007_1931_1_548) ec59007_1931_1_159 (ec59007_1931_1_599 p) ec59007_1931_1_229 ec59007_1931_1_290 (ec59007_1931_1_819 p ec59007_1931_1_35 ec59007_1931_1_159 ec59007_1931_1_258 (ec59007_1931_1_1294 p)) (ec59007_1931_1_822 p ec59007_1931_1_81 (ec59007_1931_1_599 p) ec59007_1931_1_428 (ec59007_1931_1_816 p)) (nat_lit 99) ((by decide +kernel)) (ec59007_1931_1_1795 p)

private theorem ec59007_1931_1_1803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_670 (ec59007_1931_1_1602 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_670 (ec59007_1931_1_427 p) (ec59007_1931_1_1602 p) (ec59007_1931_1_1778 p)

private theorem ec59007_1931_1_1804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_427 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_670 (ec59007_1931_1_427 p) (ec59007_1931_1_1602 p) (ec59007_1931_1_1778 p)

private theorem ec59007_1931_1_1805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_670) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_670 (ec59007_1931_1_427 p) (ec59007_1931_1_1602 p) (ec59007_1931_1_1778 p)

private theorem ec59007_1931_1_1806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_607 ec59007_1931_1_603) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_856 p ec59007_1931_1_607 ec59007_1931_1_603 Bool.true Bool.true (ec59007_1931_1_856 p ec59007_1931_1_364 ec59007_1931_1_502 Bool.false Bool.true (ec59007_1931_1_857 p ec59007_1931_1_332 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_846 p) ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_288 (nat_lit 0) (ec59007_1931_1_847 p ec59007_1931_1_36 ec59007_1931_1_159 ec59007_1931_1_259 (ec59007_1931_1_1436 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1931_1_846 p)) ec59007_1931_1_270)) (ec59007_1931_1_857 p ec59007_1931_1_480 Bool.true (nat_lit 4095) (ec59007_1931_1_851 p ec59007_1931_1_407 ec59007_1931_1_163 ec59007_1931_1_353 ec59007_1931_1_311 (ec59007_1931_1_849 p ec59007_1931_1_391 ec59007_1931_1_322 (nat_lit 10) (ec59007_1931_1_847 p ec59007_1931_1_79 ec59007_1931_1_391 ec59007_1931_1_424 (ec59007_1931_1_1301 p))) (ec59007_1931_1_854 p ec59007_1931_1_99 ec59007_1931_1_227 (nat_lit 7) (ec59007_1931_1_1497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521 (Nat.add ec59007_1931_1_226 ec59007_1931_1_181) ec59007_1931_1_407 ec59007_1931_1_163 (Nat.mul (nat_lit 10) ec59007_1931_1_201) (Nat.mul (nat_lit 7) ec59007_1931_1_136) (ec59007_1931_1_560 ec59007_1931_1_391 ec59007_1931_1_201 (nat_lit 10) (ec59007_1931_1_558 ec59007_1931_1_38 ec59007_1931_1_391 ec59007_1931_1_225 ec59007_1931_1_555)) (ec59007_1931_1_564 ec59007_1931_1_99 ec59007_1931_1_136 (nat_lit 7) (ec59007_1931_1_556 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_1931_1_985)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_559 ec59007_1931_1_409 ec59007_1931_1_164 ec59007_1931_1_226 ec59007_1931_1_181 (ec59007_1931_1_564 ec59007_1931_1_391 ec59007_1931_1_195 (nat_lit 100) (ec59007_1931_1_556 ec59007_1931_1_38 ec59007_1931_1_391 ec59007_1931_1_225 ec59007_1931_1_555)) (ec59007_1931_1_560 ec59007_1931_1_99 ec59007_1931_1_140 (nat_lit 70) (ec59007_1931_1_558 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_1931_1_985)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_1931_1_1787 p)

private theorem ec59007_1931_1_1807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_427 p) ec59007_1931_1_1047 → @Eq Real (ec59007_1931_1_427 p) (ec59007_1931_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1067 ec59007_1931_1_1047) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p (ec59007_1931_1_192 p) (ec59007_1931_1_427 p) ec59007_1931_1_1067 ec59007_1931_1_1047 (ec59007_1931_1_1794 p)

private theorem ec59007_1931_1_1809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_587 p) ec59007_1931_1_99 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_587 p) ec59007_1931_1_99) (ec59007_1931_1_599 p) ec59007_1931_1_159 (ec59007_1931_1_84 (nat_lit 0) (ec59007_1931_1_587 p) ec59007_1931_1_99 ((ec59007_1931_1_584 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_508 p) (ec59007_1931_1_573 p) ((ec59007_1931_1_505 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) ec59007_1931_1_501 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_489 p) (nat_lit 0) ec59007_1931_1_144 (ec59007_1931_1_629 p) (ec59007_1931_1_1274 p) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_799 p Bool.true Bool.false (ec59007_1931_1_688 p Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_626 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_101 p) (nat_lit 0) ec59007_1931_1_208 (ec59007_1931_1_627 p) (ec59007_1931_1_1090 p) (ec59007_1931_1_668 p))) (ec59007_1931_1_1499 p)))) (ec59007_1931_1_1207 p)))) (ec59007_1931_1_1799 p)

private theorem ec59007_1931_1_1813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_490 (ec59007_1931_1_422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) (Nat.add ec59007_1931_1_607 ec59007_1931_1_603) ec59007_1931_1_490 (ec59007_1931_1_422 p) (Nat.add ec59007_1931_1_293 ec59007_1931_1_350) (ec59007_1931_1_214 ec59007_1931_1_139) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1931_1_846 p) ec59007_1931_1_159 ec59007_1931_1_406 ec59007_1931_1_293 ec59007_1931_1_350 (ec59007_1931_1_848 p ec59007_1931_1_36 ec59007_1931_1_159 ec59007_1931_1_259 (ec59007_1931_1_1436 p)) (ec59007_1931_1_854 p ec59007_1931_1_391 ec59007_1931_1_334 (nat_lit 64) (ec59007_1931_1_848 p ec59007_1931_1_79 ec59007_1931_1_391 ec59007_1931_1_424 (ec59007_1931_1_1301 p)))) (ec59007_1931_1_847 p ec59007_1931_1_139 (ec59007_1931_1_422 p) ec59007_1931_1_597 (ec59007_1931_1_845 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_1931_1_1806 p)

private theorem ec59007_1931_1_1820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_427 p))) (Nat.mul (nat_lit 65536) ec59007_1931_1_1046) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p (ec59007_1931_1_427 p) ec59007_1931_1_1046 (nat_lit 65536) (ec59007_1931_1_1804 p)

private theorem ec59007_1931_1_1822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_401 p) ec59007_1931_1_165 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_401 p) ec59007_1931_1_165) (ec59007_1931_1_422 p) ec59007_1931_1_490 (ec59007_1931_1_84 (nat_lit 64) (ec59007_1931_1_401 p) ec59007_1931_1_99 ((ec59007_1931_1_340 p).1 (ec59007_1931_1_1581 p))) (ec59007_1931_1_1813 p)

private theorem ec59007_1931_1_1824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1931_1_401 p) ec59007_1931_1_165 (ec59007_1931_1_1822 p)

private theorem ec59007_1931_1_1825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_665 (ec59007_1931_1_119 p) (ec59007_1931_1_1599 p) (ec59007_1931_1_1803 p)

private theorem ec59007_1931_1_1826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_665 (ec59007_1931_1_1599 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_665 (ec59007_1931_1_119 p) (ec59007_1931_1_1599 p) (ec59007_1931_1_1803 p)

private theorem ec59007_1931_1_1827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_665 (ec59007_1931_1_119 p) (ec59007_1931_1_1599 p) (ec59007_1931_1_1803 p)

private theorem ec59007_1931_1_1829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_483 p) ec59007_1931_1_1150 → @LT.lt Real Real.instLT (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1057 ec59007_1931_1_1150) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1648 p (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) ec59007_1931_1_1057 ec59007_1931_1_1150 (ec59007_1931_1_1820 p)

private theorem ec59007_1931_1_1834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1931_1_119 p))) (Nat.mul (nat_lit 3) ec59007_1931_1_1038) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p (ec59007_1931_1_119 p) ec59007_1931_1_1038 (nat_lit 3) (ec59007_1931_1_1825 p)

private theorem ec59007_1931_1_1839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_657) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_657 ec59007_1931_1_50 (ec59007_1931_1_1597 p) (ec59007_1931_1_1826 p)

private theorem ec59007_1931_1_1840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_657 (ec59007_1931_1_1597 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_657 ec59007_1931_1_50 (ec59007_1931_1_1597 p) (ec59007_1931_1_1826 p)

private theorem ec59007_1931_1_1841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_657) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_657 ec59007_1931_1_50 (ec59007_1931_1_1597 p) (ec59007_1931_1_1826 p)

private theorem ec59007_1931_1_1842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_423 p) ec59007_1931_1_795 → @Eq Real (ec59007_1931_1_423 p) (ec59007_1931_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1048 ec59007_1931_1_795) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p (ec59007_1931_1_207 p) (ec59007_1931_1_423 p) ec59007_1931_1_1048 ec59007_1931_1_795 (ec59007_1931_1_1834 p)

private theorem ec59007_1931_1_1849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_643 (ec59007_1931_1_1593 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_643 ec59007_1931_1_49 (ec59007_1931_1_1593 p) (ec59007_1931_1_1840 p)

private theorem ec59007_1931_1_1850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_643 ec59007_1931_1_49 (ec59007_1931_1_1593 p) (ec59007_1931_1_1840 p)

private theorem ec59007_1931_1_1851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_643) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_643 ec59007_1931_1_49 (ec59007_1931_1_1593 p) (ec59007_1931_1_1840 p)

private theorem ec59007_1931_1_1863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_526 ec59007_1931_1_928 → @Eq Real ec59007_1931_1_526 ec59007_1931_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1013 ec59007_1931_1_928) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p ec59007_1931_1_49 ec59007_1931_1_526 ec59007_1931_1_1013 ec59007_1931_1_928 (ec59007_1931_1_1850 p)

private theorem ec59007_1931_1_1864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_549 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_623) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_623 (ec59007_1931_1_549 p) (ec59007_1931_1_1587 p) (ec59007_1931_1_1849 p)

private theorem ec59007_1931_1_1865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_623 (ec59007_1931_1_1587 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_623 (ec59007_1931_1_549 p) (ec59007_1931_1_1587 p) (ec59007_1931_1_1849 p)

private theorem ec59007_1931_1_1866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_623) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_623 (ec59007_1931_1_549 p) (ec59007_1931_1_1587 p) (ec59007_1931_1_1849 p)

private theorem ec59007_1931_1_1868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1066 ec59007_1931_1_1064) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1769 p (ec59007_1931_1_1793 p)

private theorem ec59007_1931_1_1869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1066 ec59007_1931_1_1064) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1868 p (ec59007_1931_1_348 p)

private theorem ec59007_1931_1_1877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_392 p) ec59007_1931_1_1227 → @Eq Real (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1004 ec59007_1931_1_1227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) ec59007_1931_1_1004 ec59007_1931_1_1227 (ec59007_1931_1_1864 p)

private theorem ec59007_1931_1_1878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1315) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1315 Bool.false (nat_lit 65535) (ec59007_1931_1_1869 p)

private theorem ec59007_1931_1_1884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_947 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_602 (ec59007_1931_1_947 p) (ec59007_1931_1_1579 p) (ec59007_1931_1_1865 p)

private theorem ec59007_1931_1_1885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_947 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_602 (ec59007_1931_1_947 p) (ec59007_1931_1_1579 p) (ec59007_1931_1_1865 p)

private theorem ec59007_1931_1_1886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_602 (ec59007_1931_1_1579 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_602 (ec59007_1931_1_947 p) (ec59007_1931_1_1579 p) (ec59007_1931_1_1865 p)

private theorem ec59007_1931_1_1892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1318 ec59007_1931_1_1385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1318 ec59007_1931_1_1385 Bool.false Bool.false (ec59007_1931_1_1878 p)

private theorem ec59007_1931_1_1896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_947 p))) (Nat.mul (nat_lit 65536) ec59007_1931_1_996) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p (ec59007_1931_1_947 p) ec59007_1931_1_996 (nat_lit 65536) (ec59007_1931_1_1885 p)

private theorem ec59007_1931_1_1897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_549 p) ec59007_1931_1_1000 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_947 p) (ec59007_1931_1_549 p)) (Nat.add ec59007_1931_1_997 ec59007_1931_1_1000) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p (ec59007_1931_1_947 p) (ec59007_1931_1_549 p) ec59007_1931_1_997 ec59007_1931_1_1000 (ec59007_1931_1_1884 p)

private theorem ec59007_1931_1_1900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_1106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_589 (ec59007_1931_1_1106 p) (ec59007_1931_1_1569 p) (ec59007_1931_1_1886 p)

private theorem ec59007_1931_1_1901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_589 (ec59007_1931_1_1569 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_589 (ec59007_1931_1_1106 p) (ec59007_1931_1_1569 p) (ec59007_1931_1_1886 p)

private theorem ec59007_1931_1_1902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_1106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_589 (ec59007_1931_1_1106 p) (ec59007_1931_1_1569 p) (ec59007_1931_1_1886 p)

private theorem ec59007_1931_1_1910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_427 p) (ec59007_1931_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1067 ec59007_1931_1_1047) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1807 p (ec59007_1931_1_1805 p)

private theorem ec59007_1931_1_1911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1067 ec59007_1931_1_1047) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1910 p (ec59007_1931_1_349 p)

private theorem ec59007_1931_1_1912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_978 p) ec59007_1931_1_1182 → @LT.lt Real Real.instLT (ec59007_1931_1_951 p) (ec59007_1931_1_978 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1009 ec59007_1931_1_1182) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1648 p (ec59007_1931_1_951 p) (ec59007_1931_1_978 p) ec59007_1931_1_1009 ec59007_1931_1_1182 (ec59007_1931_1_1896 p)

private theorem ec59007_1931_1_1915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_1095 p) ec59007_1931_1_1289 → @Eq Real (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_989 ec59007_1931_1_1289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) ec59007_1931_1_989 ec59007_1931_1_1289 (ec59007_1931_1_1902 p)

private theorem ec59007_1931_1_1917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_577 (ec59007_1931_1_1559 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_577 (ec59007_1931_1_936 p) (ec59007_1931_1_1559 p) (ec59007_1931_1_1901 p)

private theorem ec59007_1931_1_1918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_577) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_577 (ec59007_1931_1_936 p) (ec59007_1931_1_1559 p) (ec59007_1931_1_1901 p)

private theorem ec59007_1931_1_1919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_577) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_577 (ec59007_1931_1_936 p) (ec59007_1931_1_1559 p) (ec59007_1931_1_1901 p)

private theorem ec59007_1931_1_1924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 365072220159999)) ec59007_1931_1_1309) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1309 Bool.false (nat_lit 365072220159999) (ec59007_1931_1_1911 p)

private theorem ec59007_1931_1_1931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_150 ec59007_1931_1_729 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_936 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_984 ec59007_1931_1_729) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p (ec59007_1931_1_936 p) ec59007_1931_1_150 ec59007_1931_1_984 ec59007_1931_1_729 (ec59007_1931_1_1918 p)

private theorem ec59007_1931_1_1934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_911 p) ec59007_1931_1_1214 → @Eq Real (ec59007_1931_1_936 p) (ec59007_1931_1_911 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_983 ec59007_1931_1_1214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_936 p) (ec59007_1931_1_911 p) ec59007_1931_1_983 ec59007_1931_1_1214 (ec59007_1931_1_1919 p)

private theorem ec59007_1931_1_1938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_572 (ec59007_1931_1_1556 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_572 (ec59007_1931_1_393 p) (ec59007_1931_1_1556 p) (ec59007_1931_1_1917 p)

private theorem ec59007_1931_1_1939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_572 (ec59007_1931_1_393 p) (ec59007_1931_1_1556 p) (ec59007_1931_1_1917 p)

private theorem ec59007_1931_1_1940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_393 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_572 (ec59007_1931_1_393 p) (ec59007_1931_1_1556 p) (ec59007_1931_1_1917 p)

private theorem ec59007_1931_1_1942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_170 p) ec59007_1931_1_962 → @LE.le Real Real.instLE (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_974 ec59007_1931_1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1644 p (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) ec59007_1931_1_974 ec59007_1931_1_962 (ec59007_1931_1_1940 p)

private theorem ec59007_1931_1_1948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_170 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_563) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_563 (ec59007_1931_1_170 p) (ec59007_1931_1_1550 p) (ec59007_1931_1_1938 p)

private theorem ec59007_1931_1_1949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_170 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_563) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_563 (ec59007_1931_1_170 p) (ec59007_1931_1_1550 p) (ec59007_1931_1_1938 p)

private theorem ec59007_1931_1_1950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_563 (ec59007_1931_1_1550 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_563 (ec59007_1931_1_170 p) (ec59007_1931_1_1550 p) (ec59007_1931_1_1938 p)

private theorem ec59007_1931_1_1959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_1106 p) ec59007_1931_1_993 → @LT.lt Real Real.instLT (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_957 ec59007_1931_1_993) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1648 p (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) ec59007_1931_1_957 ec59007_1931_1_993 (ec59007_1931_1_1949 p)

private theorem ec59007_1931_1_1960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_551 (ec59007_1931_1_1548 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_551 (ec59007_1931_1_124 p) (ec59007_1931_1_1548 p) (ec59007_1931_1_1950 p)

private theorem ec59007_1931_1_1961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_551 (ec59007_1931_1_124 p) (ec59007_1931_1_1548 p) (ec59007_1931_1_1950 p)

private theorem ec59007_1931_1_1962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_124 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_551 (ec59007_1931_1_124 p) (ec59007_1931_1_1548 p) (ec59007_1931_1_1950 p)

private theorem ec59007_1931_1_1972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_395 p) ec59007_1931_1_917 → @LE.le Real Real.instLE (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_949 ec59007_1931_1_917) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1644 p (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) ec59007_1931_1_949 ec59007_1931_1_917 (ec59007_1931_1_1962 p)

private theorem ec59007_1931_1_1973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_543 (ec59007_1931_1_1534 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_543 (ec59007_1931_1_692 p) (ec59007_1931_1_1534 p) (ec59007_1931_1_1960 p)

private theorem ec59007_1931_1_1974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_692 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_543) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_543 (ec59007_1931_1_692 p) (ec59007_1931_1_1534 p) (ec59007_1931_1_1960 p)

private theorem ec59007_1931_1_1975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_692 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_543) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_543 (ec59007_1931_1_692 p) (ec59007_1931_1_1534 p) (ec59007_1931_1_1960 p)

private theorem ec59007_1931_1_1981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_124 p) ec59007_1931_1_952 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_692 p) (ec59007_1931_1_124 p)) (Nat.add ec59007_1931_1_946 ec59007_1931_1_952) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p (ec59007_1931_1_692 p) (ec59007_1931_1_124 p) ec59007_1931_1_946 ec59007_1931_1_952 (ec59007_1931_1_1974 p)

private theorem ec59007_1931_1_1982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_634 p) ec59007_1931_1_890 → @Eq Real (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_940 ec59007_1931_1_890) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) ec59007_1931_1_940 ec59007_1931_1_890 (ec59007_1931_1_1975 p)

private theorem ec59007_1931_1_1984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_754 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_529 (ec59007_1931_1_754 p) (ec59007_1931_1_1521 p) (ec59007_1931_1_1973 p)

private theorem ec59007_1931_1_1985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_529 (ec59007_1931_1_1521 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_529 (ec59007_1931_1_754 p) (ec59007_1931_1_1521 p) (ec59007_1931_1_1973 p)

private theorem ec59007_1931_1_1986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_754 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_529 (ec59007_1931_1_754 p) (ec59007_1931_1_1521 p) (ec59007_1931_1_1973 p)

private theorem ec59007_1931_1_1994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_728 p) ec59007_1931_1_1245 → @Eq Real (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_933 ec59007_1931_1_1245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) ec59007_1931_1_933 ec59007_1931_1_1245 (ec59007_1931_1_1986 p)

private theorem ec59007_1931_1_1995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_526) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_519) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_519 ec59007_1931_1_526 (ec59007_1931_1_1512 p) (ec59007_1931_1_1985 p)

private theorem ec59007_1931_1_1996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_519 (ec59007_1931_1_1512 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_519 ec59007_1931_1_526 (ec59007_1931_1_1512 p) (ec59007_1931_1_1985 p)

private theorem ec59007_1931_1_1997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_526 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_519) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_519 ec59007_1931_1_526 (ec59007_1931_1_1512 p) (ec59007_1931_1_1985 p)

private theorem ec59007_1931_1_2007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_119 p) ec59007_1931_1_1031 → @LE.le Real Real.instLE ec59007_1931_1_526 (ec59007_1931_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_926 ec59007_1931_1_1031) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1644 p ec59007_1931_1_526 (ec59007_1931_1_119 p) ec59007_1931_1_926 ec59007_1931_1_1031 (ec59007_1931_1_1995 p)

private theorem ec59007_1931_1_2011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_395 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_512 (ec59007_1931_1_395 p) (ec59007_1931_1_1503 p) (ec59007_1931_1_1996 p)

private theorem ec59007_1931_1_2012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_395 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_512 (ec59007_1931_1_395 p) (ec59007_1931_1_1503 p) (ec59007_1931_1_1996 p)

private theorem ec59007_1931_1_2013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_512 (ec59007_1931_1_1503 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_512 (ec59007_1931_1_395 p) (ec59007_1931_1_1503 p) (ec59007_1931_1_1996 p)

private theorem ec59007_1931_1_2019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_110 p) ec59007_1931_1_915 → @Eq Real (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_913 ec59007_1931_1_915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) ec59007_1931_1_913 ec59007_1931_1_915 (ec59007_1931_1_2012 p)

private theorem ec59007_1931_1_2022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_495) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_495 (ec59007_1931_1_45 p) (ec59007_1931_1_1495 p) (ec59007_1931_1_2013 p)

private theorem ec59007_1931_1_2023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_495) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_495 (ec59007_1931_1_45 p) (ec59007_1931_1_1495 p) (ec59007_1931_1_2013 p)

private theorem ec59007_1931_1_2024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_495 (ec59007_1931_1_1495 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_495 (ec59007_1931_1_45 p) (ec59007_1931_1_1495 p) (ec59007_1931_1_2013 p)

private theorem ec59007_1931_1_2035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 90) (ec59007_1931_1_45 p))) (Nat.mul (nat_lit 90) ec59007_1931_1_904) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p (ec59007_1931_1_45 p) ec59007_1931_1_904 (nat_lit 90) (ec59007_1931_1_2023 p)

private theorem ec59007_1931_1_2036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1931_1_45 p)) (Nat.mul (nat_lit 4) ec59007_1931_1_903) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1649 p (ec59007_1931_1_45 p) ec59007_1931_1_903 (nat_lit 4) (ec59007_1931_1_2022 p)

private theorem ec59007_1931_1_2041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_44 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_488) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_488 (ec59007_1931_1_44 p) (ec59007_1931_1_1487 p) (ec59007_1931_1_2024 p)

private theorem ec59007_1931_1_2042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_488 (ec59007_1931_1_1487 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_488 (ec59007_1931_1_44 p) (ec59007_1931_1_1487 p) (ec59007_1931_1_2024 p)

private theorem ec59007_1931_1_2043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_44 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_488) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_488 (ec59007_1931_1_44 p) (ec59007_1931_1_1487 p) (ec59007_1931_1_2024 p)

private theorem ec59007_1931_1_2045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_393 p) ec59007_1931_1_977 → @Eq Real (ec59007_1931_1_393 p) (ec59007_1931_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_920 ec59007_1931_1_977) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p (ec59007_1931_1_113 p) (ec59007_1931_1_393 p) ec59007_1931_1_920 ec59007_1931_1_977 (ec59007_1931_1_2035 p)

private theorem ec59007_1931_1_2048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1931_1_44 p))) (Nat.mul (nat_lit 1000) ec59007_1931_1_902) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p (ec59007_1931_1_44 p) ec59007_1931_1_902 (nat_lit 1000) (ec59007_1931_1_2043 p)

private theorem ec59007_1931_1_2053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_634 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_471 (ec59007_1931_1_634 p) (ec59007_1931_1_1462 p) (ec59007_1931_1_2042 p)

private theorem ec59007_1931_1_2054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_471 (ec59007_1931_1_1462 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_471 (ec59007_1931_1_634 p) (ec59007_1931_1_1462 p) (ec59007_1931_1_2042 p)

private theorem ec59007_1931_1_2055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_634 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_471 (ec59007_1931_1_634 p) (ec59007_1931_1_1462 p) (ec59007_1931_1_2042 p)

private theorem ec59007_1931_1_2065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_394 p) ec59007_1931_1_874 → @Eq Real (ec59007_1931_1_394 p) (ec59007_1931_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_906 ec59007_1931_1_874) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p (ec59007_1931_1_94 p) (ec59007_1931_1_394 p) ec59007_1931_1_906 ec59007_1931_1_874 (ec59007_1931_1_2048 p)

private theorem ec59007_1931_1_2066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_598 p) ec59007_1931_1_1220 → @Eq Real (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_882 ec59007_1931_1_1220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) ec59007_1931_1_882 ec59007_1931_1_1220 (ec59007_1931_1_2053 p)

private theorem ec59007_1931_1_2067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_456) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_456 (ec59007_1931_1_394 p) (ec59007_1931_1_1452 p) (ec59007_1931_1_2054 p)

private theorem ec59007_1931_1_2068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_456 (ec59007_1931_1_1452 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_456 (ec59007_1931_1_394 p) (ec59007_1931_1_1452 p) (ec59007_1931_1_2054 p)

private theorem ec59007_1931_1_2069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_456) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_456 (ec59007_1931_1_394 p) (ec59007_1931_1_1452 p) (ec59007_1931_1_2054 p)

private theorem ec59007_1931_1_2076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_947 p) (ec59007_1931_1_549 p)) (Nat.add ec59007_1931_1_997 ec59007_1931_1_1000) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1897 p (ec59007_1931_1_1866 p)

private theorem ec59007_1931_1_2080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_45 p) ec59007_1931_1_903 → @Eq Real (ec59007_1931_1_45 p) (ec59007_1931_1_394 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_875 ec59007_1931_1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p (ec59007_1931_1_394 p) (ec59007_1931_1_45 p) ec59007_1931_1_875 ec59007_1931_1_903 (ec59007_1931_1_2069 p)

private theorem ec59007_1931_1_2081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_403 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_438) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_438 (ec59007_1931_1_403 p) (ec59007_1931_1_1434 p) (ec59007_1931_1_2068 p)

private theorem ec59007_1931_1_2082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_438 (ec59007_1931_1_1434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_438 (ec59007_1931_1_403 p) (ec59007_1931_1_1434 p) (ec59007_1931_1_2068 p)

private theorem ec59007_1931_1_2083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_438) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_438 (ec59007_1931_1_403 p) (ec59007_1931_1_1434 p) (ec59007_1931_1_2068 p)

private theorem ec59007_1931_1_2088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_150 ec59007_1931_1_729 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_865 ec59007_1931_1_729) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p (ec59007_1931_1_403 p) ec59007_1931_1_150 ec59007_1931_1_865 ec59007_1931_1_729 (ec59007_1931_1_2083 p)

private theorem ec59007_1931_1_2089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_445 p) ec59007_1931_1_852 → @Eq Real (ec59007_1931_1_445 p) (ec59007_1931_1_403 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_863 ec59007_1931_1_852) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p (ec59007_1931_1_403 p) (ec59007_1931_1_445 p) ec59007_1931_1_863 ec59007_1931_1_852 (ec59007_1931_1_2081 p)

private theorem ec59007_1931_1_2090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_445 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_412 (ec59007_1931_1_445 p) (ec59007_1931_1_1406 p) (ec59007_1931_1_2082 p)

private theorem ec59007_1931_1_2091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_412 (ec59007_1931_1_1406 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_412 (ec59007_1931_1_445 p) (ec59007_1931_1_1406 p) (ec59007_1931_1_2082 p)

private theorem ec59007_1931_1_2092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_445 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_412 (ec59007_1931_1_445 p) (ec59007_1931_1_1406 p) (ec59007_1931_1_2082 p)

private theorem ec59007_1931_1_2102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_44 p) ec59007_1931_1_898 → @LE.le Real Real.instLE (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_855 ec59007_1931_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1644 p (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) ec59007_1931_1_855 ec59007_1931_1_898 (ec59007_1931_1_2090 p)

private theorem ec59007_1931_1_2103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_396 (ec59007_1931_1_401 p) (ec59007_1931_1_1355 p) (ec59007_1931_1_2091 p)

private theorem ec59007_1931_1_2104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_396 (ec59007_1931_1_1355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_396 (ec59007_1931_1_401 p) (ec59007_1931_1_1355 p) (ec59007_1931_1_2091 p)

private theorem ec59007_1931_1_2105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_401 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_396 (ec59007_1931_1_401 p) (ec59007_1931_1_1355 p) (ec59007_1931_1_2091 p)

private theorem ec59007_1931_1_2112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_432 p) ec59007_1931_1_831 → @Eq Real (ec59007_1931_1_432 p) (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_834 ec59007_1931_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p (ec59007_1931_1_401 p) (ec59007_1931_1_432 p) ec59007_1931_1_834 ec59007_1931_1_831 (ec59007_1931_1_2105 p)

private theorem ec59007_1931_1_2113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_369 (ec59007_1931_1_1299 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_369 (ec59007_1931_1_432 p) (ec59007_1931_1_1299 p) (ec59007_1931_1_2104 p)

private theorem ec59007_1931_1_2114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_369 (ec59007_1931_1_432 p) (ec59007_1931_1_1299 p) (ec59007_1931_1_2104 p)

private theorem ec59007_1931_1_2115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_369) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_369 (ec59007_1931_1_432 p) (ec59007_1931_1_1299 p) (ec59007_1931_1_2104 p)

private theorem ec59007_1931_1_2125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_132 p) ec59007_1931_1_1051 → @LE.le Real Real.instLE (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_828 ec59007_1931_1_1051) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1644 p (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) ec59007_1931_1_828 ec59007_1931_1_1051 (ec59007_1931_1_2115 p)

private theorem ec59007_1931_1_2126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_724 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_354) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_354 (ec59007_1931_1_724 p) (ec59007_1931_1_1154 p) (ec59007_1931_1_2113 p)

private theorem ec59007_1931_1_2127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_724 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_354) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_354 (ec59007_1931_1_724 p) (ec59007_1931_1_1154 p) (ec59007_1931_1_2113 p)

private theorem ec59007_1931_1_2128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_354 (ec59007_1931_1_1154 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_354 (ec59007_1931_1_724 p) (ec59007_1931_1_1154 p) (ec59007_1931_1_2113 p)

private theorem ec59007_1931_1_2147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1931_1_724 p)) (Nat.mul (nat_lit 300) ec59007_1931_1_815) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1649 p (ec59007_1931_1_724 p) ec59007_1931_1_815 (nat_lit 300) (ec59007_1931_1_2126 p)

private theorem ec59007_1931_1_2148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_323 (ec59007_1931_1_1049 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_323 (ec59007_1931_1_423 p) (ec59007_1931_1_1049 p) (ec59007_1931_1_2128 p)

private theorem ec59007_1931_1_2149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_323 (ec59007_1931_1_423 p) (ec59007_1931_1_1049 p) (ec59007_1931_1_2128 p)

private theorem ec59007_1931_1_2150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_323) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_323 (ec59007_1931_1_423 p) (ec59007_1931_1_1049 p) (ec59007_1931_1_2128 p)

private theorem ec59007_1931_1_2154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_1931_1_526 (ec59007_1931_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_926 ec59007_1931_1_1031) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2007 p (ec59007_1931_1_1827 p)

private theorem ec59007_1931_1_2166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_926 ec59007_1931_1_1031) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2154 p (ec59007_1931_1_1580 p)

private theorem ec59007_1931_1_2167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_297 ec59007_1931_1_52 (ec59007_1931_1_960 p) (ec59007_1931_1_2148 p)

private theorem ec59007_1931_1_2168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_297 ec59007_1931_1_52 (ec59007_1931_1_960 p) (ec59007_1931_1_2148 p)

private theorem ec59007_1931_1_2169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_297 (ec59007_1931_1_960 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_297 ec59007_1931_1_52 (ec59007_1931_1_960 p) (ec59007_1931_1_2148 p)

private theorem ec59007_1931_1_2180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1276) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1276 Bool.false (nat_lit 196607) (ec59007_1931_1_2166 p)

private theorem ec59007_1931_1_2181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1931_1_52)) (Nat.mul (nat_lit 10) ec59007_1931_1_789) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p ec59007_1931_1_52 ec59007_1931_1_789 (nat_lit 10) (ec59007_1931_1_2168 p)

private theorem ec59007_1931_1_2182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_52) (Nat.mul (nat_lit 256) ec59007_1931_1_786) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1649 p ec59007_1931_1_52 ec59007_1931_1_786 (nat_lit 256) (ec59007_1931_1_2167 p)

private theorem ec59007_1931_1_2183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_256) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_256 ec59007_1931_1_48 (ec59007_1931_1_879 p) (ec59007_1931_1_2169 p)

private theorem ec59007_1931_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_256 (ec59007_1931_1_879 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_256 ec59007_1931_1_48 (ec59007_1931_1_879 p) (ec59007_1931_1_2169 p)

private theorem ec59007_1931_1_2185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_256) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_256 ec59007_1931_1_48 (ec59007_1931_1_879 p) (ec59007_1931_1_2169 p)

private theorem ec59007_1931_1_2192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1931_1_48)) (Nat.mul (nat_lit 10) ec59007_1931_1_781) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p ec59007_1931_1_48 ec59007_1931_1_781 (nat_lit 10) (ec59007_1931_1_2183 p)

private theorem ec59007_1931_1_2193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_48) (Nat.mul (nat_lit 1) ec59007_1931_1_783) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1649 p ec59007_1931_1_48 ec59007_1931_1_783 (nat_lit 1) (ec59007_1931_1_2185 p)

private theorem ec59007_1931_1_2194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_186 (ec59007_1931_1_116 p) (ec59007_1931_1_775 p) (ec59007_1931_1_2184 p)

private theorem ec59007_1931_1_2195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_186 (ec59007_1931_1_775 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_186 (ec59007_1931_1_116 p) (ec59007_1931_1_775 p) (ec59007_1931_1_2184 p)

private theorem ec59007_1931_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_186 (ec59007_1931_1_116 p) (ec59007_1931_1_775 p) (ec59007_1931_1_2184 p)

private theorem ec59007_1931_1_2197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_50 ec59007_1931_1_1022 → @Eq Real ec59007_1931_1_50 ec59007_1931_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_802 ec59007_1931_1_1022) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p ec59007_1931_1_96 ec59007_1931_1_50 ec59007_1931_1_802 ec59007_1931_1_1022 (ec59007_1931_1_2181 p)

private theorem ec59007_1931_1_2201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_957 ec59007_1931_1_993) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1959 p (ec59007_1931_1_1900 p)

private theorem ec59007_1931_1_2208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_526 ec59007_1931_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1013 ec59007_1931_1_928) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1863 p (ec59007_1931_1_1997 p)

private theorem ec59007_1931_1_2209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1013 ec59007_1931_1_928) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2208 p ec59007_1931_1_697

private theorem ec59007_1931_1_2211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_143 (ec59007_1931_1_610 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_143 ec59007_1931_1_391 (ec59007_1931_1_610 p) (ec59007_1931_1_2195 p)

private theorem ec59007_1931_1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_143 ec59007_1931_1_391 (ec59007_1931_1_610 p) (ec59007_1931_1_2195 p)

private theorem ec59007_1931_1_2213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_391) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_143 ec59007_1931_1_391 (ec59007_1931_1_610 p) (ec59007_1931_1_2195 p)

private theorem ec59007_1931_1_2216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_52 ec59007_1931_1_786 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_106 ec59007_1931_1_52) (Nat.add ec59007_1931_1_791 ec59007_1931_1_786) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p ec59007_1931_1_106 ec59007_1931_1_52 ec59007_1931_1_791 ec59007_1931_1_786 (ec59007_1931_1_2193 p)

private theorem ec59007_1931_1_2217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_45 p) ec59007_1931_1_903 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_116 p) (ec59007_1931_1_45 p)) (Nat.add ec59007_1931_1_765 ec59007_1931_1_903) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p (ec59007_1931_1_116 p) (ec59007_1931_1_45 p) ec59007_1931_1_765 ec59007_1931_1_903 (ec59007_1931_1_2196 p)

private theorem ec59007_1931_1_2218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_50) ec59007_1931_1_1018 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_108 ec59007_1931_1_50)) (Nat.add ec59007_1931_1_793 ec59007_1931_1_1018) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1931_1_1641 p) ec59007_1931_1_108 ec59007_1931_1_50 ec59007_1931_1_793 ec59007_1931_1_1018 (ec59007_1931_1_2192 p)

private theorem ec59007_1931_1_2219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_754 p) ec59007_1931_1_934 → @Eq Real (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_770 ec59007_1931_1_934) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) ec59007_1931_1_770 ec59007_1931_1_934 (ec59007_1931_1_2194 p)

private theorem ec59007_1931_1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ n) (Nat.add (ec59007_1931_1_709 ec59007_1931_1_354) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1737 p (ec59007_1931_1_2127 p)

private theorem ec59007_1931_1_2222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (Nat.add (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Nat.mul (Nat.succ (nat_lit 299)) (Nat.add (ec59007_1931_1_709 ec59007_1931_1_354) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2221 p (nat_lit 299)

private theorem ec59007_1931_1_2223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_724 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2222 p ((by decide +kernel))

private theorem ec59007_1931_1_2229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1269 Bool.false (nat_lit 196607) (ec59007_1931_1_2209 p)

private theorem ec59007_1931_1_2230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (ec59007_1931_1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_91 (ec59007_1931_1_452 p) ec59007_1931_1_384 (ec59007_1931_1_2211 p)

private theorem ec59007_1931_1_2231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_91 ec59007_1931_1_384 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_91 (ec59007_1931_1_452 p) ec59007_1931_1_384 (ec59007_1931_1_2211 p)

private theorem ec59007_1931_1_2232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_452 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_91 (ec59007_1931_1_452 p) ec59007_1931_1_384 (ec59007_1931_1_2211 p)

private theorem ec59007_1931_1_2233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1931_1_391)) (Nat.mul (nat_lit 594) ec59007_1931_1_761) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1645 p ec59007_1931_1_391 ec59007_1931_1_761 (nat_lit 594) (ec59007_1931_1_2213 p)

private theorem ec59007_1931_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1931_1_391) (Nat.mul (nat_lit 100) ec59007_1931_1_763) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1649 p ec59007_1931_1_391 ec59007_1931_1_763 (nat_lit 100) (ec59007_1931_1_2212 p)

private theorem ec59007_1931_1_2236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_48 ec59007_1931_1_783 → @Eq Real ec59007_1931_1_48 ec59007_1931_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_761 ec59007_1931_1_783) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p ec59007_1931_1_391 ec59007_1931_1_48 ec59007_1931_1_761 ec59007_1931_1_783 (ec59007_1931_1_2213 p)

private theorem ec59007_1931_1_2242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_877 p) (ec59007_1931_1_740 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1070 ec59007_1931_1_824) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1743 p (ec59007_1931_1_2147 p)

private theorem ec59007_1931_1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p) ec59007_1931_1_20 ec59007_1931_1_223 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1640 p ec59007_1931_1_20 ec59007_1931_1_46 ec59007_1931_1_223 (ec59007_1931_1_2231 p)

private theorem ec59007_1931_1_2244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 ec59007_1931_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p ec59007_1931_1_20 ec59007_1931_1_46 ec59007_1931_1_223 (ec59007_1931_1_2231 p)

private theorem ec59007_1931_1_2245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 ec59007_1931_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p ec59007_1931_1_20 ec59007_1931_1_46 ec59007_1931_1_223 (ec59007_1931_1_2231 p)

private theorem ec59007_1931_1_2246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1399 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1272 ec59007_1931_1_1399) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1272 ec59007_1931_1_1399 Bool.false Bool.false (ec59007_1931_1_2229 p)

private theorem ec59007_1931_1_2247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_446 p) ec59007_1931_1_796 → @Eq Real (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_749 ec59007_1931_1_796) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) ec59007_1931_1_749 ec59007_1931_1_796 (ec59007_1931_1_2232 p)

private theorem ec59007_1931_1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_98 ec59007_1931_1_801 → @LE.le Real Real.instLE ec59007_1931_1_416 ec59007_1931_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_771 ec59007_1931_1_801) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1644 p ec59007_1931_1_416 ec59007_1931_1_98 ec59007_1931_1_771 ec59007_1931_1_801 (ec59007_1931_1_2233 p)

private theorem ec59007_1931_1_2249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_974 ec59007_1931_1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1942 p (ec59007_1931_1_1948 p)

private theorem ec59007_1931_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_974 ec59007_1931_1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2249 p (ec59007_1931_1_1097 p)

private theorem ec59007_1931_1_2254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1070 ec59007_1931_1_824) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2242 p (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1931_1_587 p) (ec59007_1931_1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1931_1_365 p)) (ec59007_1931_1_877 p) (ec59007_1931_1_740 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec59007_1931_1_646 p (ec59007_1931_1_554 p)) (ec59007_1931_1_877 p) (ec59007_1931_1_939 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1931_1_587 p) (ec59007_1931_1_554 p) (ec59007_1931_1_676 p) (ec59007_1931_1_645 p) (ec59007_1931_1_939 p) (ec59007_1931_1_591 p) (ec59007_1931_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec59007_1931_1_554 p) (ec59007_1931_1_676 p) ec59007_1931_1_99 (ec59007_1931_1_676 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec59007_1931_1_676 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec59007_1931_1_554 p) (ec59007_1931_1_587 p) (ec59007_1931_1_645 p) (ec59007_1931_1_676 p) (ec59007_1931_1_939 p) (ec59007_1931_1_562 p) (ec59007_1931_1_591 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec59007_1931_1_554 p) ec59007_1931_1_99 (ec59007_1931_1_676 p) (ec59007_1931_1_676 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec59007_1931_1_676 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_1931_1_587 p) (nat_lit 300) (ec59007_1931_1_365 p) (ec59007_1931_1_724 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1931_1_724 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1931_1_554 p) (ec59007_1931_1_365 p) Bool.false (nat_lit 300) (nat_lit 0) (ec59007_1931_1_550 p)))

private theorem ec59007_1931_1_2258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) ec59007_1931_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_707 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1639 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 269375752548469733642188806817242869432)) (ec59007_1931_1_2243 p)

private theorem ec59007_1931_1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242869432) ec59007_1931_1_707 (ec59007_1931_1_1636 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_707 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1642 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 269375752548469733642188806817242869432)) (ec59007_1931_1_2243 p)

private theorem ec59007_1931_1_2260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_239 ec59007_1931_1_1140 → @Eq Real ec59007_1931_1_46 ec59007_1931_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_743 ec59007_1931_1_1140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1650 p ec59007_1931_1_46 ec59007_1931_1_239 ec59007_1931_1_743 ec59007_1931_1_1140 (ec59007_1931_1_2244 p)

private theorem ec59007_1931_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1266 Bool.false (nat_lit 65535) (ec59007_1931_1_2250 p)

private theorem ec59007_1931_1_2262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_828 ec59007_1931_1_1051) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2125 p (ec59007_1931_1_1779 p)

private theorem ec59007_1931_1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_828 ec59007_1931_1_1051) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2262 p (ec59007_1931_1_635 p)

private theorem ec59007_1931_1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_1931_1_99)) (Nat.mul (nat_lit 18446744073709551616) ec59007_1931_1_726) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1654 p (nat_lit 18446744073709551616) (ec59007_1931_1_2259 p)

private theorem ec59007_1931_1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1931_1_99) (Nat.mul (nat_lit 1048576) ec59007_1931_1_720) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1649 p ec59007_1931_1_99 ec59007_1931_1_720 (nat_lit 1048576) (ec59007_1931_1_2258 p)

private theorem ec59007_1931_1_2266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1931_1_99)) (Nat.mul (nat_lit 69) ec59007_1931_1_726) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1654 p (nat_lit 69) (ec59007_1931_1_2259 p)

private theorem ec59007_1931_1_2267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_877 p) ec59007_1931_1_1068 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_99 (ec59007_1931_1_877 p)) (Nat.add ec59007_1931_1_720 ec59007_1931_1_1068) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1651 p ec59007_1931_1_99 (ec59007_1931_1_877 p) ec59007_1931_1_720 ec59007_1931_1_1068 (ec59007_1931_1_2258 p)

private theorem ec59007_1931_1_2272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 3650722201599606783)) ec59007_1931_1_1247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1247 Bool.false (nat_lit 3650722201599606783) (ec59007_1931_1_2263 p)

private theorem ec59007_1931_1_2276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add (nat_lit 0) ec59007_1931_1_720) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1648 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_720 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_1641 p)) (ec59007_1931_1_2258 p)

private theorem ec59007_1931_1_2277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add (nat_lit 0) ec59007_1931_1_720) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2276 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1931_1_2278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_409 ec59007_1931_1_768 → @LT.lt Real Real.instLT ec59007_1931_1_156 ec59007_1931_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_730 ec59007_1931_1_768) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1648 p ec59007_1931_1_156 ec59007_1931_1_409 ec59007_1931_1_730 ec59007_1931_1_768 (ec59007_1931_1_2266 p)

private theorem ec59007_1931_1_2279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (ec59007_1931_1_401 p) ec59007_1931_1_841 → @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_738 ec59007_1931_1_841) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1648 p ec59007_1931_1_165 (ec59007_1931_1_401 p) ec59007_1931_1_738 ec59007_1931_1_841 (ec59007_1931_1_2264 p)

private theorem ec59007_1931_1_2282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1467 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1256 ec59007_1931_1_1467) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1256 ec59007_1931_1_1467 Bool.false Bool.true (ec59007_1931_1_2272 p)

private theorem ec59007_1931_1_2285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_343 p) ec59007_1931_1_46) (Nat.add ec59007_1931_1_1072 ec59007_1931_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1699 p (ec59007_1931_1_2245 p)

private theorem ec59007_1931_1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 67343938137117433399588828855032508542)) ec59007_1931_1_734) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_734 Bool.true (nat_lit 67343938137117433399588828855032508542) (ec59007_1931_1_2277 p)

private theorem ec59007_1931_1_2295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_692 p) (ec59007_1931_1_124 p)) (Nat.add ec59007_1931_1_946 ec59007_1931_1_952) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1981 p (ec59007_1931_1_1961 p)

private theorem ec59007_1931_1_2306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_426 p) (ec59007_1931_1_452 p)) (Nat.add ec59007_1931_1_1060 ec59007_1931_1_752) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1768 p (ec59007_1931_1_2230 p)

private theorem ec59007_1931_1_2309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_99 (ec59007_1931_1_877 p)) (Nat.add ec59007_1931_1_720 ec59007_1931_1_1068) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2267 p (ec59007_1931_1_1728 p)

private theorem ec59007_1931_1_2319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_423 p) (ec59007_1931_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1048 ec59007_1931_1_795) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1842 p (ec59007_1931_1_2150 p)

private theorem ec59007_1931_1_2320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1048 ec59007_1931_1_795) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2319 p (ec59007_1931_1_347 p)

private theorem ec59007_1931_1_2327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_393 p) (ec59007_1931_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_920 ec59007_1931_1_977) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2045 p (ec59007_1931_1_1939 p)

private theorem ec59007_1931_1_2328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_920 ec59007_1931_1_977) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2327 p (ec59007_1931_1_314 p)

private theorem ec59007_1931_1_2329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1237) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1237 Bool.false (nat_lit 65535) (ec59007_1931_1_2320 p)

private theorem ec59007_1931_1_2330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_949 ec59007_1931_1_917) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1972 p (ec59007_1931_1_2011 p)

private theorem ec59007_1931_1_2331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_949 ec59007_1931_1_917) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2330 p (ec59007_1931_1_1165 p)

private theorem ec59007_1931_1_2332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_989 ec59007_1931_1_1289) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1915 p (ec59007_1931_1_2076 p)

private theorem ec59007_1931_1_2333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1243) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1243 Bool.false (nat_lit 65535) (ec59007_1931_1_2328 p)

private theorem ec59007_1931_1_2343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1236 Bool.false (nat_lit 65535) (ec59007_1931_1_2331 p)

private theorem ec59007_1931_1_2344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_50 ec59007_1931_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_802 ec59007_1931_1_1022) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2197 p (ec59007_1931_1_1839 p)

private theorem ec59007_1931_1_2345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_802 ec59007_1931_1_1022) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2344 p ec59007_1931_1_146

private theorem ec59007_1931_1_2348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1314 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1248 ec59007_1931_1_1314) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1248 ec59007_1931_1_1314 Bool.false Bool.false (ec59007_1931_1_2333 p)

private theorem ec59007_1931_1_2352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_108 ec59007_1931_1_50)) (Nat.add ec59007_1931_1_793 ec59007_1931_1_1018) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2218 p (ec59007_1931_1_1841 p)

private theorem ec59007_1931_1_2353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_755 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1239 ec59007_1931_1_755) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1239 ec59007_1931_1_755 Bool.false Bool.true (ec59007_1931_1_2343 p)

private theorem ec59007_1931_1_2354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1228 Bool.false (nat_lit 196607) (ec59007_1931_1_2345 p)

private theorem ec59007_1931_1_2364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) ec59007_1931_1_49 ec59007_1931_1_1010 → @Eq Real ec59007_1931_1_49 ec59007_1931_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1221 ec59007_1931_1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1643 p ec59007_1931_1_222 ec59007_1931_1_49 ec59007_1931_1_1221 ec59007_1931_1_1010 (ec59007_1931_1_2352 p)

private theorem ec59007_1931_1_2365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1234 ec59007_1931_1_1281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1234 ec59007_1931_1_1281 Bool.false Bool.false (ec59007_1931_1_2354 p)

private theorem ec59007_1931_1_2374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_940 ec59007_1931_1_890) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1982 p (ec59007_1931_1_2055 p)

private theorem ec59007_1931_1_2380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_940 ec59007_1931_1_890) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2374 p (ec59007_1931_1_1583 p)

private theorem ec59007_1931_1_2385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1213 Bool.false (nat_lit 65535) (ec59007_1931_1_2380 p)

private theorem ec59007_1931_1_2391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_913 ec59007_1931_1_915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2019 p (ec59007_1931_1_2036 p)

private theorem ec59007_1931_1_2392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_913 ec59007_1931_1_915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2391 p (ec59007_1931_1_316 p)

private theorem ec59007_1931_1_2394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1222 ec59007_1931_1_1259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1222 ec59007_1931_1_1259 Bool.false Bool.false (ec59007_1931_1_2385 p)

private theorem ec59007_1931_1_2397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1215) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1215 Bool.false (nat_lit 65535) (ec59007_1931_1_2392 p)

private theorem ec59007_1931_1_2414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_45 p) (ec59007_1931_1_394 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_875 ec59007_1931_1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2080 p (ec59007_1931_1_2022 p)

private theorem ec59007_1931_1_2416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_875 ec59007_1931_1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2414 p (ec59007_1931_1_458 p)

private theorem ec59007_1931_1_2425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 5570559)) ec59007_1931_1_1189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1189 Bool.false (nat_lit 5570559) (ec59007_1931_1_2416 p)

private theorem ec59007_1931_1_2426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1004 ec59007_1931_1_1227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1877 p (ec59007_1931_1_2285 p)

private theorem ec59007_1931_1_2438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_394 p) (ec59007_1931_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_906 ec59007_1931_1_874) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2065 p (ec59007_1931_1_2067 p)

private theorem ec59007_1931_1_2439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_906 ec59007_1931_1_874) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2438 p (ec59007_1931_1_315 p)

private theorem ec59007_1931_1_2451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 5570559)) ec59007_1931_1_1192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1192 Bool.false (nat_lit 5570559) (ec59007_1931_1_2439 p)

private theorem ec59007_1931_1_2453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_855 ec59007_1931_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2102 p (ec59007_1931_1_2041 p)

private theorem ec59007_1931_1_2454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_855 ec59007_1931_1_898) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2453 p (ec59007_1931_1_611 p)

private theorem ec59007_1931_1_2458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_936 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_984 ec59007_1931_1_729) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1931 p (ec59007_1931_1_2265 p)

private theorem ec59007_1931_1_2462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1197 ec59007_1931_1_1224) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1197 ec59007_1931_1_1224 Bool.false Bool.false (ec59007_1931_1_2451 p)

private theorem ec59007_1931_1_2468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 5570559999)) ec59007_1931_1_1184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1184 Bool.false (nat_lit 5570559999) (ec59007_1931_1_2454 p)

private theorem ec59007_1931_1_2471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1357 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1188 ec59007_1931_1_1357) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1188 ec59007_1931_1_1357 Bool.false Bool.true (ec59007_1931_1_2468 p)

private theorem ec59007_1931_1_2476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_770 ec59007_1931_1_934) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2219 p (ec59007_1931_1_1984 p)

private theorem ec59007_1931_1_2478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_770 ec59007_1931_1_934) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2476 p (ec59007_1931_1_811 p)

private theorem ec59007_1931_1_2482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_445 p) (ec59007_1931_1_403 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_863 ec59007_1931_1_852) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2089 p (ec59007_1931_1_2092 p)

private theorem ec59007_1931_1_2483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_863 ec59007_1931_1_852) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2482 p (ec59007_1931_1_419 p)

private theorem ec59007_1931_1_2484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1175 Bool.false (nat_lit 65535) (ec59007_1931_1_2478 p)

private theorem ec59007_1931_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_49 ec59007_1931_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1221 ec59007_1931_1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2364 p (ec59007_1931_1_1851 p)

private theorem ec59007_1931_1_2492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1221 ec59007_1931_1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2491 p ec59007_1931_1_272

private theorem ec59007_1931_1_2493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 5570559999)) ec59007_1931_1_1174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1174 Bool.false (nat_lit 5570559999) (ec59007_1931_1_2483 p)

private theorem ec59007_1931_1_2494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1180 ec59007_1931_1_1168) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1180 ec59007_1931_1_1168 Bool.false Bool.false (ec59007_1931_1_2484 p)

private theorem ec59007_1931_1_2495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1396 Bool.false (nat_lit 196607) (ec59007_1931_1_2492 p)

private theorem ec59007_1931_1_2501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_936 p) (ec59007_1931_1_911 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_983 ec59007_1931_1_1214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1934 p (ec59007_1931_1_2309 p)

private theorem ec59007_1931_1_2502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_983 ec59007_1931_1_1214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2501 p (ec59007_1931_1_909 p)

private theorem ec59007_1931_1_2503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1441 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1179 ec59007_1931_1_1441) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1179 ec59007_1931_1_1441 Bool.false Bool.false (ec59007_1931_1_2493 p)

private theorem ec59007_1931_1_2505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_116 p) (ec59007_1931_1_45 p)) (Nat.add ec59007_1931_1_765 ec59007_1931_1_903) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2217 p (ec59007_1931_1_2022 p)

private theorem ec59007_1931_1_2519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_432 p) (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_834 ec59007_1931_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2112 p (ec59007_1931_1_2114 p)

private theorem ec59007_1931_1_2520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_834 ec59007_1931_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2519 p (ec59007_1931_1_420 p)

private theorem ec59007_1931_1_2522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1248 ec59007_1931_1_1314) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2348 p (ec59007_1931_1_1924 p)

private theorem ec59007_1931_1_2526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 3650722201599606783)) ec59007_1931_1_1164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1164 Bool.false (nat_lit 3650722201599606783) (ec59007_1931_1_2520 p)

private theorem ec59007_1931_1_2532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1075 ec59007_1931_1_1167) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1701 p (ec59007_1931_1_2505 p)

private theorem ec59007_1931_1_2533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1492 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1464 ec59007_1931_1_1492) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1464 ec59007_1931_1_1492 Bool.false Bool.false (ec59007_1931_1_2522 p)

private theorem ec59007_1931_1_2541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_933 ec59007_1931_1_1245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1994 p (ec59007_1931_1_2295 p)

private theorem ec59007_1931_1_2568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_865 ec59007_1931_1_729) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2088 p (ec59007_1931_1_2265 p)

private theorem ec59007_1931_1_2570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1641 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_106 ec59007_1931_1_52) (Nat.add ec59007_1931_1_791 ec59007_1931_1_786) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2216 p (ec59007_1931_1_2167 p)

private theorem ec59007_1931_1_2574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_738 ec59007_1931_1_841) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2279 p (ec59007_1931_1_2103 p)

private theorem ec59007_1931_1_2577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_749 ec59007_1931_1_796) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2247 p (ec59007_1931_1_2149 p)

private theorem ec59007_1931_1_2578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_749 ec59007_1931_1_796) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2577 p (ec59007_1931_1_429 p)

private theorem ec59007_1931_1_2579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_882 ec59007_1931_1_1220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2066 p (ec59007_1931_1_2306 p)

private theorem ec59007_1931_1_2581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_882 ec59007_1931_1_1220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2579 p (ec59007_1931_1_1591 p)

private theorem ec59007_1931_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_48 ec59007_1931_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_761 ec59007_1931_1_783) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2236 p (ec59007_1931_1_2185 p)

private theorem ec59007_1931_1_2583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_761 ec59007_1931_1_783) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2582 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_1931_1_2584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1124) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1124 Bool.false (nat_lit 65535) (ec59007_1931_1_2578 p)

private theorem ec59007_1931_1_2587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1365 Bool.false (nat_lit 65535) (ec59007_1931_1_2581 p)

private theorem ec59007_1931_1_2588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_1931_1_416 ec59007_1931_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_771 ec59007_1931_1_801) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2248 p (ec59007_1931_1_2182 p)

private theorem ec59007_1931_1_2589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_771 ec59007_1931_1_801) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2588 p ec59007_1931_1_279

private theorem ec59007_1931_1_2591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 1900543)) ec59007_1931_1_1116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1116 Bool.false (nat_lit 1900543) (ec59007_1931_1_2583 p)

private theorem ec59007_1931_1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_951 p) (ec59007_1931_1_978 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1009 ec59007_1931_1_1182) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1912 p (ec59007_1931_1_2458 p)

private theorem ec59007_1931_1_2597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 7423)) ec59007_1931_1_1138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1138 Bool.false (nat_lit 7423) (ec59007_1931_1_2589 p)

private theorem ec59007_1931_1_2598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1127 ec59007_1931_1_1430) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1127 ec59007_1931_1_1430 Bool.false Bool.false (ec59007_1931_1_2591 p)

private theorem ec59007_1931_1_2601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1240 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1145 ec59007_1931_1_1240) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1145 ec59007_1931_1_1240 Bool.false Bool.false (ec59007_1931_1_2597 p)

private theorem ec59007_1931_1_2606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1318 ec59007_1931_1_1385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1892 p (ec59007_1931_1_2502 p)

private theorem ec59007_1931_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_156 ec59007_1931_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_730 ec59007_1931_1_768) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2278 p (ec59007_1931_1_2234 p)

private theorem ec59007_1931_1_2613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_730 ec59007_1931_1_768) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2612 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec59007_1931_1_2617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 63103)) ec59007_1931_1_1103) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1103 Bool.true (nat_lit 63103) (ec59007_1931_1_2613 p)

private theorem ec59007_1931_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1057 ec59007_1931_1_1150) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1829 p (ec59007_1931_1_2568 p)

private theorem ec59007_1931_1_2620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1057 ec59007_1931_1_1150) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2619 p (ec59007_1931_1_527 p)

private theorem ec59007_1931_1_2621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1111 ec59007_1931_1_1198) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1111 ec59007_1931_1_1198 Bool.true Bool.false (ec59007_1931_1_2617 p)

private theorem ec59007_1931_1_2622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 5570559999)) ec59007_1931_1_1352) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1352 Bool.true (nat_lit 5570559999) (ec59007_1931_1_2620 p)

private theorem ec59007_1931_1_2623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_738 ec59007_1931_1_841) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2574 p (ec59007_1931_1_1824 p)

private theorem ec59007_1931_1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 3650722201599606783)) ec59007_1931_1_1139) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1139 Bool.true (nat_lit 3650722201599606783) (ec59007_1931_1_2623 p)

private theorem ec59007_1931_1_2630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1234 ec59007_1931_1_1281) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2365 p (ec59007_1931_1_2180 p)

private theorem ec59007_1931_1_2632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1455 ec59007_1931_1_1516) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1455 ec59007_1931_1_1516 Bool.false Bool.true (ec59007_1931_1_2630 p)

private theorem ec59007_1931_1_2638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1239 ec59007_1931_1_755) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2353 p (ec59007_1931_1_2286 p)

private theorem ec59007_1931_1_2639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1416 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1340 ec59007_1931_1_1416) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1340 ec59007_1931_1_1416 Bool.true Bool.true (ec59007_1931_1_2638 p)

private theorem ec59007_1931_1_2642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1222 ec59007_1931_1_1259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2394 p (ec59007_1931_1_2254 p)

private theorem ec59007_1931_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1450 ec59007_1931_1_1488) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1450 ec59007_1931_1_1488 Bool.false Bool.false (ec59007_1931_1_2642 p)

private theorem ec59007_1931_1_2653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1272 ec59007_1931_1_1399) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2246 p (ec59007_1931_1_2495 p)

private theorem ec59007_1931_1_2680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_46 ec59007_1931_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_743 ec59007_1931_1_1140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2260 p (ec59007_1931_1_2570 p)

private theorem ec59007_1931_1_2681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_743 ec59007_1931_1_1140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2680 p ec59007_1931_1_268

private theorem ec59007_1931_1_2682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1197 ec59007_1931_1_1224) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2462 p (ec59007_1931_1_2397 p)

private theorem ec59007_1931_1_2684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1646 p ec59007_1931_1_1285 Bool.false (nat_lit 65535) (ec59007_1931_1_2681 p)

private theorem ec59007_1931_1_2688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1288 ec59007_1931_1_1134) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1288 ec59007_1931_1_1134 Bool.false Bool.false (ec59007_1931_1_2684 p)

private theorem ec59007_1931_1_2713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1145 ec59007_1931_1_1240) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2601 p (ec59007_1931_1_2329 p)

private theorem ec59007_1931_1_2721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1180 ec59007_1931_1_1168) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2494 p (ec59007_1931_1_2526 p)

private theorem ec59007_1931_1_2723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1425 ec59007_1931_1_1494) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1425 ec59007_1931_1_1494 Bool.false Bool.false (ec59007_1931_1_2721 p)

private theorem ec59007_1931_1_2729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1111 ec59007_1931_1_1198) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2621 p (ec59007_1931_1_2425 p)

private theorem ec59007_1931_1_2731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1188 ec59007_1931_1_1357) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2471 p (ec59007_1931_1_2622 p)

private theorem ec59007_1931_1_2736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1464 ec59007_1931_1_1492) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2533 p (ec59007_1931_1_2606 p)

private theorem ec59007_1931_1_2737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1540 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1555 ec59007_1931_1_1540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1555 ec59007_1931_1_1540 Bool.false Bool.false (ec59007_1931_1_2736 p)

private theorem ec59007_1931_1_2753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1179 ec59007_1931_1_1441) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2503 p (ec59007_1931_1_2682 p)

private theorem ec59007_1931_1_2759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1256 ec59007_1931_1_1467) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2282 p (ec59007_1931_1_2731 p)

private theorem ec59007_1931_1_2761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1288 ec59007_1931_1_1134) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2688 p (ec59007_1931_1_2584 p)

private theorem ec59007_1931_1_2763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1439 ec59007_1931_1_1480) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1439 ec59007_1931_1_1480 Bool.false Bool.false (ec59007_1931_1_2761 p)

private theorem ec59007_1931_1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1450 ec59007_1931_1_1488) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2645 p (ec59007_1931_1_2653 p)

private theorem ec59007_1931_1_2768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1560 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1549 ec59007_1931_1_1560) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1549 ec59007_1931_1_1560 Bool.false Bool.true (ec59007_1931_1_2767 p)

private theorem ec59007_1931_1_2769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1127 ec59007_1931_1_1430) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2598 p (ec59007_1931_1_2713 p)

private theorem ec59007_1931_1_2776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1340 ec59007_1931_1_1416) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2639 p (ec59007_1931_1_2729 p)

private theorem ec59007_1931_1_2777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1505 ec59007_1931_1_1546) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1505 ec59007_1931_1_1546 Bool.true Bool.false (ec59007_1931_1_2776 p)

private theorem ec59007_1931_1_2786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1455 ec59007_1931_1_1516) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2632 p (ec59007_1931_1_2759 p)

private theorem ec59007_1931_1_2790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1425 ec59007_1931_1_1494) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2723 p (ec59007_1931_1_2753 p)

private theorem ec59007_1931_1_2797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1439 ec59007_1931_1_1480) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2763 p (ec59007_1931_1_2769 p)

private theorem ec59007_1931_1_2807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1549 ec59007_1931_1_1560) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2768 p (ec59007_1931_1_2786 p)

private theorem ec59007_1931_1_2808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1655 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1615 ec59007_1931_1_1655) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1615 ec59007_1931_1_1655 Bool.true Bool.true (ec59007_1931_1_2807 p)

private theorem ec59007_1931_1_2811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1555 ec59007_1931_1_1540) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2737 p (ec59007_1931_1_2797 p)

private theorem ec59007_1931_1_2812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1505 ec59007_1931_1_1546) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2777 p (ec59007_1931_1_2790 p)

private theorem ec59007_1931_1_2814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1585 ec59007_1931_1_1608) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1647 p ec59007_1931_1_1585 ec59007_1931_1_1608 Bool.true Bool.false (ec59007_1931_1_2812 p)

private theorem ec59007_1931_1_2820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1585 ec59007_1931_1_1608) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2814 p (ec59007_1931_1_2811 p)

private theorem ec59007_1931_1_2821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) ec59007_1931_1_1688 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1641 p) (Nat.add ec59007_1931_1_1685 ec59007_1931_1_1688) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1718 p (ec59007_1931_1_2820 p)

private theorem ec59007_1931_1_2825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT (ec59007_1931_1_131 p) (ec59007_1931_1_1099 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p) h

private theorem ec59007_1931_1_2826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_1099 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_131 p) (ec59007_1931_1_1099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_1931_1_47 p)).1 (ec59007_1931_1_2825 p h)

private theorem ec59007_1931_1_2827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_1099 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1931_1_131 p) (ec59007_1931_1_1099 p) (ec59007_1931_1_2825 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_378 p) (ec59007_1931_1_131 p) (ec59007_1931_1_1001 p) (OAI.NumberTheory.ABC.Effective.Params.primes_card_q842 p))

private theorem ec59007_1931_1_2828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_936 p) (ec59007_1931_1_536 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_536 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ (ec59007_1931_1_945 p (ec59007_1931_1_536 p)).2.2.2.2.2.2.2.2.2.2.1 (ec59007_1931_1_2826 p h)

private theorem ec59007_1931_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_1029 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec59007_1931_1_74 (ec59007_1931_1_1332 p) (Nat.add ec59007_1931_1_244 ec59007_1931_1_375) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_1029 p) (nat_lit 0) (ec59007_1931_1_114 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1931_1_1339 p)) (ec59007_1931_1_1344 p (nat_lit 1) (ec59007_1931_1_1029 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec59007_1931_1_1532 p)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_1339 p) ec59007_1931_1_244 ec59007_1931_1_375 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_1339 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_1099 p) (nat_lit 0) ec59007_1931_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_1339 p)) (ec59007_1931_1_1345 p ec59007_1931_1_34 (ec59007_1931_1_1099 p) (ec59007_1931_1_1056 p) (ec59007_1931_1_1343 p)) (ec59007_1931_1_2826 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_1339 p) (ec59007_1931_1_1099 p) (ec59007_1931_1_1039 p) ec59007_1931_1_210 ec59007_1931_1_196 (ec59007_1931_1_1344 p ec59007_1931_1_34 (ec59007_1931_1_1099 p) (ec59007_1931_1_1056 p) (ec59007_1931_1_1343 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_1339 p) (ec59007_1931_1_1029 p) ec59007_1931_1_120 (nat_lit 10) (ec59007_1931_1_1345 p (nat_lit 1) (ec59007_1931_1_1029 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec59007_1931_1_1532 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_1931_1_936 p) (ec59007_1931_1_536 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec59007_1931_1_318 p)) (ec59007_1931_1_1099 p) (ec59007_1931_1_1039 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1931_1_1099 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_1931_1_936 p) (nat_lit 10) (ec59007_1931_1_318 p) (ec59007_1931_1_1029 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_1931_1_1029 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_1931_1_536 p) (ec59007_1931_1_318 p) Bool.false (nat_lit 10) (nat_lit 0) (ec59007_1931_1_531 p)))))

private theorem ec59007_1931_1_2830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_318 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1931_1_318 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_318 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1931_1_1029 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec59007_1931_1_1016 p).2.2.2.1 (ec59007_1931_1_715 p)) (ec59007_1931_1_2829 p h))

private theorem ec59007_1931_1_2831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_66 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_66 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ (ec59007_1931_1_276 p).2.2.2.2.1 (ec59007_1931_1_2830 p h)

private theorem ec59007_1931_1_2832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_936 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1931_1_936 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_936 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1931_1_1029 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_936 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_318 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_1029 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1931_1_1016 p).1 (ec59007_1931_1_715 p)) (ec59007_1931_1_2829 p h))

private theorem ec59007_1931_1_2833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_536 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_318 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_1931_1_536 p) (ec59007_1931_1_318 p) Bool.false (nat_lit 10) (nat_lit 1) (ec59007_1931_1_531 p) ((by decide +kernel))).1 (ec59007_1931_1_2830 p h)

private theorem ec59007_1931_1_2834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_936 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1931_1_936 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_936 p) (ec59007_1931_1_2832 p h))

private theorem ec59007_1931_1_2835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_686 p) (ec59007_1931_1_71 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_686 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_71 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1931_1_686 p) (ec59007_1931_1_71 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_66 p) (ec59007_1931_1_747 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1931_1_66 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_66 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1931_1_318 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_66 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_318 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1931_1_276 p).1 (ec59007_1931_1_664 p)) (ec59007_1931_1_2830 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 (ec59007_1931_1_66 p) (ec59007_1931_1_747 p) (ec59007_1931_1_92 p)))

private theorem ec59007_1931_1_2836_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_365 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1931_1_365 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_365 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1931_1_724 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1931_1_587 p) (ec59007_1931_1_365 p)).2.2.2.2.2.1 ((ec59007_1931_1_584 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_508 p) (ec59007_1931_1_573 p) ((ec59007_1931_1_505 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) ec59007_1931_1_501 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_489 p) (nat_lit 0) ec59007_1931_1_144 (ec59007_1931_1_629 p) (ec59007_1931_1_1274 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec59007_1931_1_799 p Bool.false Bool.false (ec59007_1931_1_688 p Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_626 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_101 p) (nat_lit 0) ec59007_1931_1_208 (ec59007_1931_1_627 p) (ec59007_1931_1_1090 p) (ec59007_1931_1_43 p).1)) (ec59007_1931_1_1499 p)))) (ec59007_1931_1_1207 p)))) (ec59007_1931_1_2223 p (ec59007_1931_1_2821 p (ec59007_1931_1_2808 p (ec59007_1931_1_1647 p ec59007_1931_1_1570 ec59007_1931_1_1566 Bool.true Bool.true (ec59007_1931_1_1647 p ec59007_1931_1_1511 ec59007_1931_1_1504 Bool.false Bool.true (ec59007_1931_1_1647 p ec59007_1931_1_1423 ec59007_1931_1_1369 Bool.false Bool.false (ec59007_1931_1_1646 p ec59007_1931_1_1421 Bool.false (nat_lit 65535) (ec59007_1931_1_2332 p (ec59007_1931_1_2828 p h))) (ec59007_1931_1_2587 p)) (ec59007_1931_1_1647 p ec59007_1931_1_1371 ec59007_1931_1_1400 Bool.true Bool.false (ec59007_1931_1_2596 p (ec59007_1931_1_2834 p h)) (ec59007_1931_1_1646 p ec59007_1931_1_1395 Bool.false (nat_lit 65535) (ec59007_1931_1_2426 p (ec59007_1931_1_2833 p h))))) (ec59007_1931_1_1647 p ec59007_1931_1_1482 ec59007_1931_1_1518 Bool.false Bool.true (ec59007_1931_1_1647 p ec59007_1931_1_1381 ec59007_1931_1_1270 Bool.false Bool.false (ec59007_1931_1_1646 p ec59007_1931_1_1376 Bool.false (nat_lit 65535) (ec59007_1931_1_2532 p (ec59007_1931_1_2831 p h))) (ec59007_1931_1_2261 p)) (ec59007_1931_1_1647 p ec59007_1931_1_1278 ec59007_1931_1_1466 Bool.true Bool.true (ec59007_1931_1_1646 p ec59007_1931_1_1271 Bool.true (nat_lit 65535) (ec59007_1931_1_2201 p (ec59007_1931_1_2827 p h))) (ec59007_1931_1_1647 p ec59007_1931_1_1393 ec59007_1931_1_1146 Bool.false Bool.true (ec59007_1931_1_1646 p ec59007_1931_1_1390 Bool.false (nat_lit 65535) (ec59007_1931_1_2541 p (ec59007_1931_1_2835 p h))) (ec59007_1931_1_2624 p)))))))))

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2836_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2836_q842_oai
