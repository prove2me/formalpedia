-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.transfer_cost_le_card_primes_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:48.84781+00:00
-- url     : https://prove2.me/submissions/ae6e95b6-f070-4c1e-a86b-ea30821012b7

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
import Theorems.hex_e4.hex_8c.Thm_OAI_NumberTheory_ABC_Cost_Final_width_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_35.hex_d6.Thm_OAI_NumberTheory_ABC_Effective_Params_primes_card_q842
import Theorems.hex_ad.hex_fb.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1931_1_2824_q842
import Theorems.hex_23.hex_1b.Thm_OAI_NumberTheory_ABC_Effective_Price_ec59007_1931_1_2836_q842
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
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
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
import Theorems.hex_e0.hex_92.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_q842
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

private theorem ec59007_1931_1_1622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)

private theorem ec59007_1931_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)

private theorem ec59007_1931_1_1625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 269375752548469733642188806817242868240) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 269375752548469733642188806817242868240) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 269375752548469733642188806817242868240) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)

private theorem ec59007_1931_1_1626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_699 (ec59007_1931_1_1619 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)

private theorem ec59007_1931_1_1627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_1624 p)

private theorem ec59007_1931_1_1637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_99) ec59007_1931_1_704 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_99)) (Nat.mul n ec59007_1931_1_704) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p ec59007_1931_1_99 ec59007_1931_1_704

private theorem ec59007_1931_1_1665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_814 (ec59007_1931_1_1663 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13468629171098458153212866553412075632640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13468629171098458153212866553412075632640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13468629171098458153212866553412075632640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)

private theorem ec59007_1931_1_1670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_1666 p)

private theorem ec59007_1931_1_1680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_99 ec59007_1931_1_829 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_99) (Nat.mul n ec59007_1931_1_829) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p ec59007_1931_1_99 ec59007_1931_1_829

private theorem ec59007_1931_1_1682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_391 ec59007_1931_1_861 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1931_1_391) (Nat.mul n ec59007_1931_1_861) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p ec59007_1931_1_391 ec59007_1931_1_861

private theorem ec59007_1931_1_1690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_696 (ec59007_1931_1_1617 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_696 (ec59007_1931_1_343 p) (ec59007_1931_1_1617 p) (ec59007_1931_1_1626 p)

private theorem ec59007_1931_1_1693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_615 (Nat.add ec59007_1931_1_513 ec59007_1931_1_788) (Bool.or Bool.true Bool.true) :=
  ec59007_1931_1_632 ec59007_1931_1_513 ec59007_1931_1_788 Bool.true Bool.true (ec59007_1931_1_633 ec59007_1931_1_498 Bool.true (nat_lit 12799) (ec59007_1931_1_631 ec59007_1931_1_156 ec59007_1931_1_103 ec59007_1931_1_281 ec59007_1931_1_372 (ec59007_1931_1_706 (nat_lit 69) ec59007_1931_1_1413) (ec59007_1931_1_628 ec59007_1931_1_48 ec59007_1931_1_355 (nat_lit 100) (ec59007_1931_1_621 ec59007_1931_1_141 ec59007_1931_1_48 ec59007_1931_1_481 ec59007_1931_1_624)) ec59007_1931_1_1618)) (ec59007_1931_1_632 ec59007_1931_1_499 ec59007_1931_1_601 Bool.true Bool.false (ec59007_1931_1_633 ec59007_1931_1_482 Bool.true (nat_lit 99) (ec59007_1931_1_631 ec59007_1931_1_145 ec59007_1931_1_102 ec59007_1931_1_301 ec59007_1931_1_362 (ec59007_1931_1_706 (nat_lit 20493) ec59007_1931_1_1413) (ec59007_1931_1_628 ec59007_1931_1_50 ec59007_1931_1_330 (nat_lit 1280) (ec59007_1931_1_621 ec59007_1931_1_60 ec59007_1931_1_50 ec59007_1931_1_390 ec59007_1931_1_1085)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_1931_1_129 ec59007_1931_1_484 (Nat.add ec59007_1931_1_476 ec59007_1931_1_478) ec59007_1931_1_145 ec59007_1931_1_102 (Nat.mul (nat_lit 20493) ec59007_1931_1_209) (Nat.mul (nat_lit 1280) ec59007_1931_1_266) (ec59007_1931_1_544 ec59007_1931_1_99 ec59007_1931_1_209 (nat_lit 20493) (ec59007_1931_1_534 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_1931_1_1118)) (ec59007_1931_1_546 ec59007_1931_1_50 ec59007_1931_1_266 (nat_lit 1280) (ec59007_1931_1_539 ec59007_1931_1_33 ec59007_1931_1_50 ec59007_1931_1_250 ec59007_1931_1_918)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_537 ec59007_1931_1_476 ec59007_1931_1_478 Bool.true Bool.false (ec59007_1931_1_545 ec59007_1931_1_451 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_537 ec59007_1931_1_145 ec59007_1931_1_112 ec59007_1931_1_234 ec59007_1931_1_337 (ec59007_1931_1_546 ec59007_1931_1_99 ec59007_1931_1_193 (nat_lit 20493) (ec59007_1931_1_539 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_1931_1_1118)) (ec59007_1931_1_544 ec59007_1931_1_52 ec59007_1931_1_294 (nat_lit 12800) (ec59007_1931_1_534 ec59007_1931_1_80 ec59007_1931_1_52 ec59007_1931_1_382 ec59007_1931_1_540)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_1931_1_134 ec59007_1931_1_575 (Nat.add ec59007_1931_1_467 ec59007_1931_1_491) ec59007_1931_1_145 ec59007_1931_1_112 (Nat.mul (nat_lit 20493) ec59007_1931_1_198) (Nat.mul (nat_lit 12800) ec59007_1931_1_292) (ec59007_1931_1_656 ec59007_1931_1_99 ec59007_1931_1_198 (nat_lit 20493) (ec59007_1931_1_649 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_1931_1_1284)) (ec59007_1931_1_655 ec59007_1931_1_52 ec59007_1931_1_292 (nat_lit 12800) (ec59007_1931_1_636 ec59007_1931_1_88 ec59007_1931_1_52 ec59007_1931_1_518 ec59007_1931_1_647)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_648 ec59007_1931_1_467 ec59007_1931_1_491 Bool.true Bool.false (ec59007_1931_1_654 ec59007_1931_1_440 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_648 ec59007_1931_1_156 ec59007_1931_1_409 ec59007_1931_1_261 ec59007_1931_1_285 (ec59007_1931_1_655 ec59007_1931_1_99 ec59007_1931_1_183 (nat_lit 69) (ec59007_1931_1_636 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_1931_1_1284)) (ec59007_1931_1_656 ec59007_1931_1_391 ec59007_1931_1_251 (nat_lit 100) (ec59007_1931_1_649 ec59007_1931_1_18 ec59007_1931_1_391 ec59007_1931_1_264 ec59007_1931_1_1102)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_1931_1_654 ec59007_1931_1_473 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_1931_1_648 ec59007_1931_1_416 ec59007_1931_1_98 ec59007_1931_1_309 ec59007_1931_1_339 (ec59007_1931_1_655 ec59007_1931_1_391 ec59007_1931_1_228 (nat_lit 594) (ec59007_1931_1_636 ec59007_1931_1_18 ec59007_1931_1_391 ec59007_1931_1_264 ec59007_1931_1_1102)) (ec59007_1931_1_656 ec59007_1931_1_52 ec59007_1931_1_308 (nat_lit 256) (ec59007_1931_1_649 ec59007_1931_1_88 ec59007_1931_1_52 ec59007_1931_1_518 ec59007_1931_1_647)) ec59007_1931_1_279)))))) (ec59007_1931_1_545 ec59007_1931_1_459 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_537 ec59007_1931_1_96 ec59007_1931_1_50 ec59007_1931_1_335 ec59007_1931_1_236 (ec59007_1931_1_546 ec59007_1931_1_52 ec59007_1931_1_289 (nat_lit 10) (ec59007_1931_1_539 ec59007_1931_1_80 ec59007_1931_1_52 ec59007_1931_1_382 ec59007_1931_1_540)) (ec59007_1931_1_534 ec59007_1931_1_33 ec59007_1931_1_50 ec59007_1931_1_250 ec59007_1931_1_918) ec59007_1931_1_146)))))) (ec59007_1931_1_633 ec59007_1931_1_582 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_615 ec59007_1931_1_222 ec59007_1931_1_49 ec59007_1931_1_511 ec59007_1931_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_1931_1_615 ec59007_1931_1_108 ec59007_1931_1_50 ec59007_1931_1_377 ec59007_1931_1_328 (ec59007_1931_1_630 ec59007_1931_1_48 ec59007_1931_1_352 (nat_lit 10) (ec59007_1931_1_625 ec59007_1931_1_141 ec59007_1931_1_48 ec59007_1931_1_481 ec59007_1931_1_624)) (ec59007_1931_1_625 ec59007_1931_1_60 ec59007_1931_1_50 ec59007_1931_1_390 ec59007_1931_1_1085)) (ec59007_1931_1_621 ec59007_1931_1_29 ec59007_1931_1_49 ec59007_1931_1_262 ec59007_1931_1_1255) ec59007_1931_1_272)))

private theorem ec59007_1931_1_1694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_46 ec59007_1931_1_718 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_343 p) ec59007_1931_1_46) (Nat.add ec59007_1931_1_1063 ec59007_1931_1_718) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p (ec59007_1931_1_343 p) ec59007_1931_1_46 ec59007_1931_1_1063 ec59007_1931_1_718 (ec59007_1931_1_1622 p ec59007_1931_1_696 (ec59007_1931_1_343 p) (ec59007_1931_1_1617 p) (ec59007_1931_1_1626 p))

private theorem ec59007_1931_1_1695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_271 p) ec59007_1931_1_1162 → @Eq Real (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1061 ec59007_1931_1_1162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) ec59007_1931_1_1061 ec59007_1931_1_1162 (ec59007_1931_1_1625 p ec59007_1931_1_696 (ec59007_1931_1_343 p) (ec59007_1931_1_1617 p) (ec59007_1931_1_1626 p))

private theorem ec59007_1931_1_1696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_343 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_804) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_804 (ec59007_1931_1_343 p) (ec59007_1931_1_1662 p) (ec59007_1931_1_1667 p)

private theorem ec59007_1931_1_1697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_804 (ec59007_1931_1_1662 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_804 (ec59007_1931_1_343 p) (ec59007_1931_1_1662 p) (ec59007_1931_1_1667 p)

private theorem ec59007_1931_1_1698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_343 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_804) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_804 (ec59007_1931_1_343 p) (ec59007_1931_1_1662 p) (ec59007_1931_1_1667 p)

private theorem ec59007_1931_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_887 p) (Nat.add ec59007_1931_1_461 ec59007_1931_1_465) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_887 p) ec59007_1931_1_461 ec59007_1931_1_465 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_887 p) ec59007_1931_1_156 (ec59007_1931_1_515 p) ec59007_1931_1_224 ec59007_1931_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_887 p) ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_881 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1449 p))) (ec59007_1931_1_894 p (ec59007_1931_1_503 p) ec59007_1931_1_282 (nat_lit 100) (ec59007_1931_1_885 p ec59007_1931_1_81 (ec59007_1931_1_503 p) (ec59007_1931_1_605 p) (ec59007_1931_1_892 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1476) ec59007_1931_1_194 (ec59007_1931_1_745 p) (Nat.add ec59007_1931_1_388 ec59007_1931_1_772) ec59007_1931_1_156 (ec59007_1931_1_515 p) (Nat.mul (nat_lit 69) ec59007_1931_1_254) (Nat.mul (nat_lit 100) ec59007_1931_1_299) (ec59007_1931_1_807 p ec59007_1931_1_99 ec59007_1931_1_254 (nat_lit 69) (ec59007_1931_1_805 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec59007_1931_1_1471 p))) (ec59007_1931_1_810 p (ec59007_1931_1_503 p) ec59007_1931_1_299 (nat_lit 100) (ec59007_1931_1_803 p ec59007_1931_1_9 (ec59007_1931_1_503 p) ec59007_1931_1_237 (ec59007_1931_1_1429 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_809 p ec59007_1931_1_388 ec59007_1931_1_772 Bool.false Bool.true (ec59007_1931_1_808 p ec59007_1931_1_360 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_798 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_162 p) (nat_lit 0) ec59007_1931_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_798 p)) (ec59007_1931_1_805 p ec59007_1931_1_76 (ec59007_1931_1_162 p) (ec59007_1931_1_586 p) (ec59007_1931_1_1286 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_159 (ec59007_1931_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_1931_1_99 (ec59007_1931_1_101 p) ((ec59007_1931_1_43 p).2 (ec59007_1931_1_668 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)))) (ec59007_1931_1_809 p ec59007_1931_1_494 ec59007_1931_1_588 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_798 p) ec59007_1931_1_156 ec59007_1931_1_103 ec59007_1931_1_303 ec59007_1931_1_370 (ec59007_1931_1_810 p ec59007_1931_1_99 ec59007_1931_1_252 (nat_lit 69) (ec59007_1931_1_803 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1476)) (ec59007_1931_1_1471 p))) (ec59007_1931_1_807 p ec59007_1931_1_48 ec59007_1931_1_361 (nat_lit 100) (ec59007_1931_1_805 p ec59007_1931_1_127 ec59007_1931_1_48 (ec59007_1931_1_683 p) (ec59007_1931_1_806 p))) ec59007_1931_1_1618) (ec59007_1931_1_808 p ec59007_1931_1_569 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_798 p) (ec59007_1931_1_302 p) (ec59007_1931_1_503 p) ec59007_1931_1_492 ec59007_1931_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1931_1_798 p) (ec59007_1931_1_162 p) ec59007_1931_1_48 ec59007_1931_1_321 ec59007_1931_1_357 (ec59007_1931_1_803 p ec59007_1931_1_76 (ec59007_1931_1_162 p) (ec59007_1931_1_586 p) (ec59007_1931_1_1286 p)) (ec59007_1931_1_803 p ec59007_1931_1_127 ec59007_1931_1_48 (ec59007_1931_1_683 p) (ec59007_1931_1_806 p))) (ec59007_1931_1_805 p ec59007_1931_1_9 (ec59007_1931_1_503 p) ec59007_1931_1_237 (ec59007_1931_1_1429 p)) (ec59007_1931_1_1054 p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_887 p) ec59007_1931_1_444 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_887 p) (ec59007_1931_1_524 p) (ec59007_1931_1_506 p) ec59007_1931_1_231 ec59007_1931_1_290 (ec59007_1931_1_881 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1326 p)) (ec59007_1931_1_881 p ec59007_1931_1_81 (ec59007_1931_1_503 p) (ec59007_1931_1_605 p) (ec59007_1931_1_892 p)) (ec59007_1931_1_504 p)))

private theorem ec59007_1931_1_1702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687)

private theorem ec59007_1931_1_1703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1679 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1687 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1679 ec59007_1931_1_1687

private theorem ec59007_1931_1_1704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1679 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1687 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1703 p Bool.true

private theorem ec59007_1931_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1679 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1687 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1704 p Bool.true

private theorem ec59007_1931_1_1706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_936 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1702 p (ec59007_1931_1_936 p)

private theorem ec59007_1931_1_1707 :
    @LT.lt Real Real.instLT ec59007_1931_1_160 ec59007_1931_1_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_1931_1_180 ec59007_1931_1_557 (Nat.add ec59007_1931_1_513 ec59007_1931_1_788) ec59007_1931_1_160 ec59007_1931_1_109 (Nat.mul (nat_lit 5865) ec59007_1931_1_230) (Nat.mul (nat_lit 256) ec59007_1931_1_296) (ec59007_1931_1_628 ec59007_1931_1_99 ec59007_1931_1_230 (nat_lit 5865) (ec59007_1931_1_621 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_1931_1_1336)) (ec59007_1931_1_630 ec59007_1931_1_49 ec59007_1931_1_296 (nat_lit 256) (ec59007_1931_1_625 ec59007_1931_1_29 ec59007_1931_1_49 ec59007_1931_1_262 ec59007_1931_1_1255)) (nat_lit 499) ((by decide +kernel)) ec59007_1931_1_1693

private theorem ec59007_1931_1_1708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_936 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1706 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p))

private theorem ec59007_1931_1_1709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_936 p) ec59007_1931_1_959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ n) (Nat.add ky ec59007_1931_1_959)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1708 p ec59007_1931_1_959

private theorem ec59007_1931_1_1710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_936 p) ec59007_1931_1_959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p))) (Nat.mul (nat_lit 2) ec59007_1931_1_1058) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_1931_1_1058) ec59007_1931_1_959)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1709 p (Nat.mul (nat_lit 2) ec59007_1931_1_1058)

private theorem ec59007_1931_1_1711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1684 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1686 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1684 ec59007_1931_1_1686) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1684 ec59007_1931_1_1686

private theorem ec59007_1931_1_1712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1684 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1686 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1684 ec59007_1931_1_1686) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1711 p Bool.true

private theorem ec59007_1931_1_1713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1684 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1686 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1684 ec59007_1931_1_1686) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1712 p Bool.true

private theorem ec59007_1931_1_1722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 (Nat.add ec59007_1931_1_221 ec59007_1931_1_310) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_713 ec59007_1931_1_160 ec59007_1931_1_109 ec59007_1931_1_221 ec59007_1931_1_310 (ec59007_1931_1_721 ec59007_1931_1_99 ec59007_1931_1_187 (nat_lit 5865) (ec59007_1931_1_711 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_1931_1_1331)) (ec59007_1931_1_717 ec59007_1931_1_49 ec59007_1931_1_245 (nat_lit 256) (ec59007_1931_1_714 ec59007_1931_1_8 ec59007_1931_1_49 ec59007_1931_1_265 ec59007_1931_1_1194)) ec59007_1931_1_1707

private theorem ec59007_1931_1_1723 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 ec59007_1931_1_469 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 (Nat.add ec59007_1931_1_442 ec59007_1931_1_469) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1931_1_713 ec59007_1931_1_442 ec59007_1931_1_469 Bool.true Bool.false ec59007_1931_1_1722

private theorem ec59007_1931_1_1724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_690) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_690 (ec59007_1931_1_877 p) (ec59007_1931_1_1609 p) (ec59007_1931_1_1690 p)

private theorem ec59007_1931_1_1725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_877 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_690) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_690 (ec59007_1931_1_877 p) (ec59007_1931_1_1609 p) (ec59007_1931_1_1690 p)

private theorem ec59007_1931_1_1726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_690 (ec59007_1931_1_1609 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_690 (ec59007_1931_1_877 p) (ec59007_1931_1_1609 p) (ec59007_1931_1_1690 p)

private theorem ec59007_1931_1_1727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_530 p) ec59007_1931_1_206 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_833 p) (ec59007_1931_1_468 ec59007_1931_1_465) (ec59007_1931_1_530 p) ec59007_1931_1_206 ec59007_1931_1_287 ec59007_1931_1_241 (ec59007_1931_1_894 p (ec59007_1931_1_524 p) ec59007_1931_1_229 (nat_lit 100) (ec59007_1931_1_885 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1326 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1931_1_887 p) ec59007_1931_1_156 ec59007_1931_1_241 (ec59007_1931_1_894 p ec59007_1931_1_99 ec59007_1931_1_200 (nat_lit 69) (ec59007_1931_1_885 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1449 p)))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_1700 p)

private theorem ec59007_1931_1_1731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1931_1_713 (Nat.add ec59007_1931_1_442 ec59007_1931_1_469) (Bool.or Bool.true Bool.false) :=
  ec59007_1931_1_1723 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1931_1_713 ec59007_1931_1_434 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1931_1_713 ec59007_1931_1_49 ec59007_1931_1_526 ec59007_1931_1_248 ec59007_1931_1_313 (ec59007_1931_1_711 ec59007_1931_1_8 ec59007_1931_1_49 ec59007_1931_1_265 ec59007_1931_1_1194) (ec59007_1931_1_714 ec59007_1931_1_85 ec59007_1931_1_526 ec59007_1931_1_387 ec59007_1931_1_710) ec59007_1931_1_697))

private theorem ec59007_1931_1_1732 :
    @LT.lt Real Real.instLT ec59007_1931_1_160 ec59007_1931_1_538 :=
  ec59007_1931_1_167 ec59007_1931_1_684 (Nat.add ec59007_1931_1_442 ec59007_1931_1_469) ec59007_1931_1_160 ec59007_1931_1_538 ec59007_1931_1_235 (Nat.mul (nat_lit 256) ec59007_1931_1_305) (ec59007_1931_1_717 ec59007_1931_1_99 ec59007_1931_1_171 (nat_lit 5865) (ec59007_1931_1_714 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_1931_1_1331)) (ec59007_1931_1_721 ec59007_1931_1_526 ec59007_1931_1_305 (nat_lit 256) (ec59007_1931_1_711 ec59007_1931_1_85 ec59007_1931_1_526 ec59007_1931_1_387 ec59007_1931_1_710)) (nat_lit 0) ((by decide +kernel)) ec59007_1931_1_1731

private theorem ec59007_1931_1_1733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) (Nat.add ec59007_1931_1_298 ec59007_1931_1_224) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_963 p) (ec59007_1931_1_530 p) ec59007_1931_1_206 ec59007_1931_1_298 ec59007_1931_1_224 (ec59007_1931_1_969 p (ec59007_1931_1_524 p) ec59007_1931_1_231 (nat_lit 100) (ec59007_1931_1_965 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1388 p))) (ec59007_1931_1_969 p ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_965 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1463 p))) (ec59007_1931_1_1727 p)

private theorem ec59007_1931_1_1734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_46 ec59007_1931_1_843 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_343 p) ec59007_1931_1_46) (Nat.add ec59007_1931_1_1158 ec59007_1931_1_843) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_343 p) ec59007_1931_1_46 ec59007_1931_1_1158 ec59007_1931_1_843 (ec59007_1931_1_1698 p)

private theorem ec59007_1931_1_1735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) ec59007_1931_1_462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) (Nat.add ec59007_1931_1_433 ec59007_1931_1_462) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_963 p) ec59007_1931_1_433 ec59007_1931_1_462 Bool.true Bool.false (ec59007_1931_1_1733 p)

private theorem ec59007_1931_1_1736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_271 p) ec59007_1931_1_1287 → @Eq Real (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1159 ec59007_1931_1_1287) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) ec59007_1931_1_1159 ec59007_1931_1_1287 (ec59007_1931_1_1696 p)

private theorem ec59007_1931_1_1739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p))) (Nat.mul (nat_lit 2) ec59007_1931_1_1058) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p (ec59007_1931_1_877 p) ec59007_1931_1_1058 (nat_lit 2) (ec59007_1931_1_1725 p)

private theorem ec59007_1931_1_1740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) (Nat.add ec59007_1931_1_221 ec59007_1931_1_338) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_737 p) ec59007_1931_1_160 ec59007_1931_1_538 ec59007_1931_1_221 ec59007_1931_1_338 (ec59007_1931_1_746 p ec59007_1931_1_99 ec59007_1931_1_187 (nat_lit 5865) (ec59007_1931_1_739 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_1931_1_1354 p))) (ec59007_1931_1_748 p ec59007_1931_1_526 ec59007_1931_1_313 (nat_lit 256) (ec59007_1931_1_736 p ec59007_1931_1_85 ec59007_1931_1_526 (ec59007_1931_1_408 p) (ec59007_1931_1_731 p))) ec59007_1931_1_1732

private theorem ec59007_1931_1_1741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) ec59007_1931_1_463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) (Nat.add ec59007_1931_1_453 ec59007_1931_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1931_1_737 p) ec59007_1931_1_453 ec59007_1931_1_463 Bool.true Bool.false (ec59007_1931_1_1740 p)

private theorem ec59007_1931_1_1742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_963 p) (Nat.add ec59007_1931_1_433 ec59007_1931_1_462) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1735 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_963 p) ec59007_1931_1_441 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1931_1_963 p) (ec59007_1931_1_585 p) (ec59007_1931_1_524 p) ec59007_1931_1_290 ec59007_1931_1_229 (ec59007_1931_1_965 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_605 p) (ec59007_1931_1_968 p)) (ec59007_1931_1_967 p ec59007_1931_1_35 (ec59007_1931_1_524 p) ec59007_1931_1_258 (ec59007_1931_1_1388 p)) (ec59007_1931_1_1211 p)))

private theorem ec59007_1931_1_1744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_681 (ec59007_1931_1_1604 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_681 (ec59007_1931_1_426 p) (ec59007_1931_1_1604 p) (ec59007_1931_1_1726 p)

private theorem ec59007_1931_1_1745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_681 (ec59007_1931_1_426 p) (ec59007_1931_1_1604 p) (ec59007_1931_1_1726 p)

private theorem ec59007_1931_1_1746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_426 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_681 (ec59007_1931_1_426 p) (ec59007_1931_1_1604 p) (ec59007_1931_1_1726 p)

private theorem ec59007_1931_1_1747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_787 (ec59007_1931_1_1661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_787 (ec59007_1931_1_426 p) (ec59007_1931_1_1661 p) (ec59007_1931_1_1697 p)

private theorem ec59007_1931_1_1748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_426 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_787) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_787 (ec59007_1931_1_426 p) (ec59007_1931_1_1661 p) (ec59007_1931_1_1697 p)

private theorem ec59007_1931_1_1750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_600 p) ec59007_1931_1_206 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_921 p) (Nat.add ec59007_1931_1_433 ec59007_1931_1_462) (ec59007_1931_1_600 p) ec59007_1931_1_206 ec59007_1931_1_336 ec59007_1931_1_241 (ec59007_1931_1_971 p (ec59007_1931_1_585 p) ec59007_1931_1_282 (nat_lit 100) (ec59007_1931_1_967 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_605 p) (ec59007_1931_1_968 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1931_1_963 p) ec59007_1931_1_156 ec59007_1931_1_241 (ec59007_1931_1_971 p ec59007_1931_1_99 ec59007_1931_1_200 (nat_lit 69) (ec59007_1931_1_967 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1463 p)))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_1742 p)

private theorem ec59007_1931_1_1751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_737 p) (Nat.add ec59007_1931_1_453 ec59007_1931_1_463) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1741 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_737 p) ec59007_1931_1_431 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_737 p) ec59007_1931_1_526 (ec59007_1931_1_119 p) ec59007_1931_1_305 ec59007_1931_1_245 (ec59007_1931_1_739 p ec59007_1931_1_85 ec59007_1931_1_526 (ec59007_1931_1_408 p) (ec59007_1931_1_731 p)) (ec59007_1931_1_736 p ec59007_1931_1_8 (ec59007_1931_1_119 p) ec59007_1931_1_265 (ec59007_1931_1_1217 p)) (ec59007_1931_1_1580 p)))

private theorem ec59007_1931_1_1752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_1738 Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 ec59007_1931_1_1738) Bool.true → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_1738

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

private theorem ec59007_1931_1_1765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_452 p) ec59007_1931_1_732 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_426 p) (ec59007_1931_1_452 p)) (Nat.add ec59007_1931_1_1040 ec59007_1931_1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p (ec59007_1931_1_426 p) (ec59007_1931_1_452 p) ec59007_1931_1_1040 ec59007_1931_1_732 (ec59007_1931_1_1745 p)

private theorem ec59007_1931_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_168 p) ec59007_1931_1_1042 → @Eq Real (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1044 ec59007_1931_1_1042) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) ec59007_1931_1_1044 ec59007_1931_1_1042 (ec59007_1931_1_1746 p)

private theorem ec59007_1931_1_1767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_669 p) (Nat.add ec59007_1931_1_479 ec59007_1931_1_477) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1764 p (ec59007_1931_1_679 p ec59007_1931_1_457 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_669 p) (ec59007_1931_1_176 p) (ec59007_1931_1_422 p) ec59007_1931_1_324 ec59007_1931_1_257 (ec59007_1931_1_678 p (ec59007_1931_1_119 p) ec59007_1931_1_306 (nat_lit 300) (ec59007_1931_1_675 p ec59007_1931_1_87 (ec59007_1931_1_119 p) (ec59007_1931_1_535 p) (ec59007_1931_1_673 p))) (ec59007_1931_1_671 p ec59007_1931_1_21 (ec59007_1931_1_422 p) ec59007_1931_1_240 (ec59007_1931_1_1151 p)) (ec59007_1931_1_346 p)))

private theorem ec59007_1931_1_1770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_452 p) ec59007_1931_1_853 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_426 p) (ec59007_1931_1_452 p)) (Nat.add ec59007_1931_1_1156 ec59007_1931_1_853) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_426 p) (ec59007_1931_1_452 p) ec59007_1931_1_1156 ec59007_1931_1_853 (ec59007_1931_1_1748 p)

private theorem ec59007_1931_1_1771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1030 p) (Nat.add ec59007_1931_1_460 ec59007_1931_1_466) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1761 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1931_1_1030 p) ec59007_1931_1_436 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1931_1_1030 p) (ec59007_1931_1_592 p) (ec59007_1931_1_599 p) ec59007_1931_1_282 ec59007_1931_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1931_1_1030 p) (ec59007_1931_1_585 p) ec59007_1931_1_282 (ec59007_1931_1_1025 p ec59007_1931_1_81 (ec59007_1931_1_585 p) (ec59007_1931_1_691 p) (ec59007_1931_1_1026 p))) (ec59007_1931_1_1025 p ec59007_1931_1_35 (ec59007_1931_1_599 p) ec59007_1931_1_258 (ec59007_1931_1_1424 p)) (ec59007_1931_1_583 p)))

private theorem ec59007_1931_1_1773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_147 (ec59007_1931_1_449 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_1931_1_122 (ec59007_1931_1_614 p) (Nat.add ec59007_1931_1_479 ec59007_1931_1_477) ec59007_1931_1_147 (ec59007_1931_1_449 p) (Nat.mul (nat_lit 439875) ec59007_1931_1_202) (Nat.mul (nat_lit 64) ec59007_1931_1_255) (ec59007_1931_1_680 p ec59007_1931_1_99 ec59007_1931_1_202 (nat_lit 439875) (ec59007_1931_1_671 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_1931_1_1310 p))) (ec59007_1931_1_678 p (ec59007_1931_1_422 p) ec59007_1931_1_255 (nat_lit 64) (ec59007_1931_1_675 p ec59007_1931_1_21 (ec59007_1931_1_422 p) ec59007_1931_1_240 (ec59007_1931_1_1151 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_1931_1_1767 p)

private theorem ec59007_1931_1_1774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_672 (ec59007_1931_1_1601 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_672 (ec59007_1931_1_132 p) (ec59007_1931_1_1601 p) (ec59007_1931_1_1744 p)

private theorem ec59007_1931_1_1775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_672) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_672 (ec59007_1931_1_132 p) (ec59007_1931_1_1601 p) (ec59007_1931_1_1744 p)

private theorem ec59007_1931_1_1776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_672) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_672 (ec59007_1931_1_132 p) (ec59007_1931_1_1601 p) (ec59007_1931_1_1744 p)

private theorem ec59007_1931_1_1777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_300 ec59007_1931_1_368) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_851 p ec59007_1931_1_147 (ec59007_1931_1_449 p) ec59007_1931_1_300 ec59007_1931_1_368 (ec59007_1931_1_849 p ec59007_1931_1_99 ec59007_1931_1_242 (nat_lit 439875) (ec59007_1931_1_847 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_1931_1_1470 p))) (ec59007_1931_1_854 p (ec59007_1931_1_422 p) ec59007_1931_1_359 (nat_lit 64) (ec59007_1931_1_848 p ec59007_1931_1_139 (ec59007_1931_1_422 p) ec59007_1931_1_597 (ec59007_1931_1_845 p))) (ec59007_1931_1_1773 p)

private theorem ec59007_1931_1_1781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_1931_1_493) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_857 p ec59007_1931_1_493 Bool.true (nat_lit 9) (ec59007_1931_1_1777 p)

private theorem ec59007_1931_1_1782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_156 (ec59007_1931_1_613 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_991 p) (Nat.add ec59007_1931_1_460 ec59007_1931_1_466) ec59007_1931_1_156 (ec59007_1931_1_613 p) ec59007_1931_1_241 ec59007_1931_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_1030 p) ec59007_1931_1_99 ec59007_1931_1_200 (nat_lit 69) (ec59007_1931_1_1025 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1484 p))) (ec59007_1931_1_1033 p (ec59007_1931_1_599 p) ec59007_1931_1_231 (nat_lit 100) (ec59007_1931_1_1028 p ec59007_1931_1_35 (ec59007_1931_1_599 p) ec59007_1931_1_258 (ec59007_1931_1_1424 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_1771 p)

private theorem ec59007_1931_1_1783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) ec59007_1931_1_345 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_516 ec59007_1931_1_345) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_856 p ec59007_1931_1_516 ec59007_1931_1_345 Bool.true Bool.true (ec59007_1931_1_1781 p)

private theorem ec59007_1931_1_1784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_782 (ec59007_1931_1_1660 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_782 (ec59007_1931_1_132 p) (ec59007_1931_1_1660 p) (ec59007_1931_1_1747 p)

private theorem ec59007_1931_1_1786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_782) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_782 (ec59007_1931_1_132 p) (ec59007_1931_1_1660 p) (ec59007_1931_1_1747 p)

private theorem ec59007_1931_1_1787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_516 ec59007_1931_1_345) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1783 p (ec59007_1931_1_857 p ec59007_1931_1_291 Bool.true (nat_lit 4370077) (ec59007_1931_1_851 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_846 p)) (ec59007_1931_1_1497 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_1931_1_1788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_224 ec59007_1931_1_336) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_823 p ec59007_1931_1_156 (ec59007_1931_1_613 p) ec59007_1931_1_224 ec59007_1931_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1931_1_817 p) ec59007_1931_1_99 ec59007_1931_1_191 (nat_lit 69) (ec59007_1931_1_822 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1419 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1931_1_817 p) (ec59007_1931_1_599 p) ec59007_1931_1_282 (nat_lit 100) (ec59007_1931_1_819 p ec59007_1931_1_81 (ec59007_1931_1_599 p) ec59007_1931_1_428 (ec59007_1931_1_816 p))) (ec59007_1931_1_1782 p)

private theorem ec59007_1931_1_1789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1931_1_132 p))) (Nat.mul (nat_lit 10000) ec59007_1931_1_1037) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p (ec59007_1931_1_132 p) ec59007_1931_1_1037 (nat_lit 10000) (ec59007_1931_1_1776 p)

private theorem ec59007_1931_1_1790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_1931_1_132 p)) (Nat.mul (nat_lit 6) ec59007_1931_1_1034) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1630 p (ec59007_1931_1_132 p) ec59007_1931_1_1034 (nat_lit 6) (ec59007_1931_1_1775 p)

private theorem ec59007_1931_1_1791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) ec59007_1931_1_319 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_461 ec59007_1931_1_319) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_825 p ec59007_1931_1_461 ec59007_1931_1_319 Bool.true Bool.true (ec59007_1931_1_1788 p)

private theorem ec59007_1931_1_1792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_461 ec59007_1931_1_319) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1791 p (ec59007_1931_1_826 p ec59007_1931_1_238 Bool.true (nat_lit 68) (ec59007_1931_1_823 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_817 p)) (ec59007_1931_1_819 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) (ec59007_1931_1_1419 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_1931_1_1795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_817 p) (Nat.add ec59007_1931_1_344 ec59007_1931_1_548) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_825 p ec59007_1931_1_344 ec59007_1931_1_548 Bool.false Bool.true (ec59007_1931_1_826 p ec59007_1931_1_283 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_817 p) ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_231 (nat_lit 0) (ec59007_1931_1_822 p ec59007_1931_1_35 ec59007_1931_1_159 ec59007_1931_1_258 (ec59007_1931_1_1294 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1931_1_817 p)) ec59007_1931_1_270)) (ec59007_1931_1_1792 p)

private theorem ec59007_1931_1_1796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_666 (ec59007_1931_1_427 p) (ec59007_1931_1_1596 p) (ec59007_1931_1_1774 p)

private theorem ec59007_1931_1_1797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_666 (ec59007_1931_1_1596 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_666 (ec59007_1931_1_427 p) (ec59007_1931_1_1596 p) (ec59007_1931_1_1774 p)

private theorem ec59007_1931_1_1798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_427 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_666) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_666 (ec59007_1931_1_427 p) (ec59007_1931_1_1596 p) (ec59007_1931_1_1774 p)

private theorem ec59007_1931_1_1799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_159 (ec59007_1931_1_599 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_177 (ec59007_1931_1_764 p) (Nat.add ec59007_1931_1_344 ec59007_1931_1_548) ec59007_1931_1_159 (ec59007_1931_1_599 p) ec59007_1931_1_229 ec59007_1931_1_290 (ec59007_1931_1_819 p ec59007_1931_1_35 ec59007_1931_1_159 ec59007_1931_1_258 (ec59007_1931_1_1294 p)) (ec59007_1931_1_822 p ec59007_1931_1_81 (ec59007_1931_1_599 p) ec59007_1931_1_428 (ec59007_1931_1_816 p)) (nat_lit 99) ((by decide +kernel)) (ec59007_1931_1_1795 p)

private theorem ec59007_1931_1_1800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_427 p) ec59007_1931_1_1024 → @Eq Real (ec59007_1931_1_427 p) (ec59007_1931_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1041 ec59007_1931_1_1024) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p (ec59007_1931_1_192 p) (ec59007_1931_1_427 p) ec59007_1931_1_1041 ec59007_1931_1_1024 (ec59007_1931_1_1789 p)

private theorem ec59007_1931_1_1806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_846 p) (Nat.add ec59007_1931_1_607 ec59007_1931_1_603) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_856 p ec59007_1931_1_607 ec59007_1931_1_603 Bool.true Bool.true (ec59007_1931_1_856 p ec59007_1931_1_364 ec59007_1931_1_502 Bool.false Bool.true (ec59007_1931_1_857 p ec59007_1931_1_332 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1931_1_846 p) ec59007_1931_1_159 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_288 (nat_lit 0) (ec59007_1931_1_847 p ec59007_1931_1_36 ec59007_1931_1_159 ec59007_1931_1_259 (ec59007_1931_1_1436 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1931_1_846 p)) ec59007_1931_1_270)) (ec59007_1931_1_857 p ec59007_1931_1_480 Bool.true (nat_lit 4095) (ec59007_1931_1_851 p ec59007_1931_1_407 ec59007_1931_1_163 ec59007_1931_1_353 ec59007_1931_1_311 (ec59007_1931_1_849 p ec59007_1931_1_391 ec59007_1931_1_322 (nat_lit 10) (ec59007_1931_1_847 p ec59007_1931_1_79 ec59007_1931_1_391 ec59007_1931_1_424 (ec59007_1931_1_1301 p))) (ec59007_1931_1_854 p ec59007_1931_1_99 ec59007_1931_1_227 (nat_lit 7) (ec59007_1931_1_1497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_1931_1_82 ec59007_1931_1_521 (Nat.add ec59007_1931_1_226 ec59007_1931_1_181) ec59007_1931_1_407 ec59007_1931_1_163 (Nat.mul (nat_lit 10) ec59007_1931_1_201) (Nat.mul (nat_lit 7) ec59007_1931_1_136) (ec59007_1931_1_560 ec59007_1931_1_391 ec59007_1931_1_201 (nat_lit 10) (ec59007_1931_1_558 ec59007_1931_1_38 ec59007_1931_1_391 ec59007_1931_1_225 ec59007_1931_1_555)) (ec59007_1931_1_564 ec59007_1931_1_99 ec59007_1931_1_136 (nat_lit 7) (ec59007_1931_1_556 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_1931_1_985)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1931_1_559 ec59007_1931_1_409 ec59007_1931_1_164 ec59007_1931_1_226 ec59007_1931_1_181 (ec59007_1931_1_564 ec59007_1931_1_391 ec59007_1931_1_195 (nat_lit 100) (ec59007_1931_1_556 ec59007_1931_1_38 ec59007_1931_1_391 ec59007_1931_1_225 ec59007_1931_1_555)) (ec59007_1931_1_560 ec59007_1931_1_99 ec59007_1931_1_140 (nat_lit 70) (ec59007_1931_1_558 (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_1931_1_985)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_1931_1_1787 p)

private theorem ec59007_1931_1_1808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_427 p))) (Nat.mul (nat_lit 65536) ec59007_1931_1_1017) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p (ec59007_1931_1_427 p) ec59007_1931_1_1017 (nat_lit 65536) (ec59007_1931_1_1798 p)

private theorem ec59007_1931_1_1809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_587 p) ec59007_1931_1_99 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_587 p) ec59007_1931_1_99) (ec59007_1931_1_599 p) ec59007_1931_1_159 (ec59007_1931_1_84 (nat_lit 0) (ec59007_1931_1_587 p) ec59007_1931_1_99 ((ec59007_1931_1_584 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_508 p) (ec59007_1931_1_573 p) ((ec59007_1931_1_505 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec59007_1931_1_61 (ec59007_1931_1_574 p) ec59007_1931_1_501 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_489 p) (nat_lit 0) ec59007_1931_1_144 (ec59007_1931_1_629 p) (ec59007_1931_1_1274 p) (nat_lit 0) ((by decide +kernel)) (ec59007_1931_1_799 p Bool.true Bool.false (ec59007_1931_1_688 p Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1931_1_626 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1931_1_101 p) (nat_lit 0) ec59007_1931_1_208 (ec59007_1931_1_627 p) (ec59007_1931_1_1090 p) (ec59007_1931_1_668 p))) (ec59007_1931_1_1499 p)))) (ec59007_1931_1_1207 p)))) (ec59007_1931_1_1799 p)

private theorem ec59007_1931_1_1810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_99 (ec59007_1931_1_587 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1931_1_587 p) ec59007_1931_1_99 (ec59007_1931_1_1809 p)

private theorem ec59007_1931_1_1811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_1931_1_99 (ec59007_1931_1_587 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 ec59007_1931_1_99 (ec59007_1931_1_587 p) (ec59007_1931_1_1810 p)

private theorem ec59007_1931_1_1812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1931_1_554 p) (ec59007_1931_1_587 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1931_1_587 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_q842 Bool.false (ec59007_1931_1_554 p) (ec59007_1931_1_587 p)).1 (ec59007_1931_1_1811 p)

private theorem ec59007_1931_1_1813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_490 (ec59007_1931_1_422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_1931_1_178 (ec59007_1931_1_778 p) (Nat.add ec59007_1931_1_607 ec59007_1931_1_603) ec59007_1931_1_490 (ec59007_1931_1_422 p) (Nat.add ec59007_1931_1_293 ec59007_1931_1_350) (ec59007_1931_1_214 ec59007_1931_1_139) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1931_1_846 p) ec59007_1931_1_159 ec59007_1931_1_406 ec59007_1931_1_293 ec59007_1931_1_350 (ec59007_1931_1_848 p ec59007_1931_1_36 ec59007_1931_1_159 ec59007_1931_1_259 (ec59007_1931_1_1436 p)) (ec59007_1931_1_854 p ec59007_1931_1_391 ec59007_1931_1_334 (nat_lit 64) (ec59007_1931_1_848 p ec59007_1931_1_79 ec59007_1931_1_391 ec59007_1931_1_424 (ec59007_1931_1_1301 p)))) (ec59007_1931_1_847 p ec59007_1931_1_139 (ec59007_1931_1_422 p) ec59007_1931_1_597 (ec59007_1931_1_845 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_1931_1_1806 p)

private theorem ec59007_1931_1_1814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_427 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_769) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_769 (ec59007_1931_1_427 p) (ec59007_1931_1_1659 p) (ec59007_1931_1_1784 p)

private theorem ec59007_1931_1_1816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_769 (ec59007_1931_1_1659 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_769 (ec59007_1931_1_427 p) (ec59007_1931_1_1659 p) (ec59007_1931_1_1784 p)

private theorem ec59007_1931_1_1817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_658) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_658 (ec59007_1931_1_119 p) (ec59007_1931_1_1592 p) (ec59007_1931_1_1797 p)

private theorem ec59007_1931_1_1818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_658) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_658 (ec59007_1931_1_119 p) (ec59007_1931_1_1592 p) (ec59007_1931_1_1797 p)

private theorem ec59007_1931_1_1819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_658 (ec59007_1931_1_1592 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_658 (ec59007_1931_1_119 p) (ec59007_1931_1_1592 p) (ec59007_1931_1_1797 p)

private theorem ec59007_1931_1_1822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_401 p) ec59007_1931_1_165 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1931_1_401 p) ec59007_1931_1_165) (ec59007_1931_1_422 p) ec59007_1931_1_490 (ec59007_1931_1_84 (nat_lit 64) (ec59007_1931_1_401 p) ec59007_1931_1_99 ((ec59007_1931_1_340 p).1 (ec59007_1931_1_1581 p))) (ec59007_1931_1_1813 p)

private theorem ec59007_1931_1_1823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_483 p) ec59007_1931_1_1131 → @LT.lt Real Real.instLT (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1036 ec59007_1931_1_1131) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1634 p (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) ec59007_1931_1_1036 ec59007_1931_1_1131 (ec59007_1931_1_1808 p)

private theorem ec59007_1931_1_1824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1931_1_401 p) ec59007_1931_1_165 (ec59007_1931_1_1822 p)

private theorem ec59007_1931_1_1828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1931_1_119 p))) (Nat.mul (nat_lit 3) ec59007_1931_1_1011) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p (ec59007_1931_1_119 p) ec59007_1931_1_1011 (nat_lit 3) (ec59007_1931_1_1817 p)

private theorem ec59007_1931_1_1830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_427 p))) (Nat.mul (nat_lit 65536) ec59007_1931_1_1142) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p (ec59007_1931_1_427 p) ec59007_1931_1_1142 (nat_lit 65536) (ec59007_1931_1_1814 p)

private theorem ec59007_1931_1_1831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_637) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_637 ec59007_1931_1_50 (ec59007_1931_1_1588 p) (ec59007_1931_1_1819 p)

private theorem ec59007_1931_1_1832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_637) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_637 ec59007_1931_1_50 (ec59007_1931_1_1588 p) (ec59007_1931_1_1819 p)

private theorem ec59007_1931_1_1833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_637 (ec59007_1931_1_1588 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_637 ec59007_1931_1_50 (ec59007_1931_1_1588 p) (ec59007_1931_1_1819 p)

private theorem ec59007_1931_1_1835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_423 p) ec59007_1931_1_790 → @Eq Real (ec59007_1931_1_423 p) (ec59007_1931_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1023 ec59007_1931_1_790) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p (ec59007_1931_1_207 p) (ec59007_1931_1_423 p) ec59007_1931_1_1023 ec59007_1931_1_790 (ec59007_1931_1_1828 p)

private theorem ec59007_1931_1_1836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_760 (ec59007_1931_1_1657 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_760 (ec59007_1931_1_119 p) (ec59007_1931_1_1657 p) (ec59007_1931_1_1816 p)

private theorem ec59007_1931_1_1843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_483 p) ec59007_1931_1_1253 → @LT.lt Real Real.instLT (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1148 ec59007_1931_1_1253) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1675 p (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) ec59007_1931_1_1148 ec59007_1931_1_1253 (ec59007_1931_1_1830 p)

private theorem ec59007_1931_1_1844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_616 (ec59007_1931_1_1586 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_616 ec59007_1931_1_49 (ec59007_1931_1_1586 p) (ec59007_1931_1_1833 p)

private theorem ec59007_1931_1_1845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_616 ec59007_1931_1_49 (ec59007_1931_1_1586 p) (ec59007_1931_1_1833 p)

private theorem ec59007_1931_1_1846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_616 ec59007_1931_1_49 (ec59007_1931_1_1586 p) (ec59007_1931_1_1833 p)

private theorem ec59007_1931_1_1852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_526 ec59007_1931_1_910 → @Eq Real ec59007_1931_1_526 ec59007_1931_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_998 ec59007_1931_1_910) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p ec59007_1931_1_49 ec59007_1931_1_526 ec59007_1931_1_998 ec59007_1931_1_910 (ec59007_1931_1_1845 p)

private theorem ec59007_1931_1_1854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_750) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_750 (ec59007_1931_1_422 p) (ec59007_1931_1_1656 p) (ec59007_1931_1_1836 p)

private theorem ec59007_1931_1_1855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_750 (ec59007_1931_1_1656 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_750 (ec59007_1931_1_422 p) (ec59007_1931_1_1656 p) (ec59007_1931_1_1836 p)

private theorem ec59007_1931_1_1856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_606 (ec59007_1931_1_1582 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_606 (ec59007_1931_1_549 p) (ec59007_1931_1_1582 p) (ec59007_1931_1_1844 p)

private theorem ec59007_1931_1_1857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_606) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_606 (ec59007_1931_1_549 p) (ec59007_1931_1_1582 p) (ec59007_1931_1_1844 p)

private theorem ec59007_1931_1_1858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_549 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_606) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_606 (ec59007_1931_1_549 p) (ec59007_1931_1_1582 p) (ec59007_1931_1_1844 p)

private theorem ec59007_1931_1_1859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_426 p) (ec59007_1931_1_168 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1044 ec59007_1931_1_1042) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1766 p (ec59007_1931_1_1790 p)

private theorem ec59007_1931_1_1860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1044 ec59007_1931_1_1042) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1859 p (ec59007_1931_1_348 p)

private theorem ec59007_1931_1_1867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_392 p) ec59007_1931_1_1209 → @Eq Real (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_987 ec59007_1931_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) ec59007_1931_1_987 ec59007_1931_1_1209 (ec59007_1931_1_1858 p)

private theorem ec59007_1931_1_1870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1302) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1302 Bool.false (nat_lit 65535) (ec59007_1931_1_1860 p)

private theorem ec59007_1931_1_1871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_422 p))) (Nat.mul (nat_lit 65536) ec59007_1931_1_1132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p (ec59007_1931_1_422 p) ec59007_1931_1_1132 (nat_lit 65536) (ec59007_1931_1_1854 p)

private theorem ec59007_1931_1_1872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_947 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_590) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_590 (ec59007_1931_1_947 p) (ec59007_1931_1_1574 p) (ec59007_1931_1_1856 p)

private theorem ec59007_1931_1_1873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_590 (ec59007_1931_1_1574 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_590 (ec59007_1931_1_947 p) (ec59007_1931_1_1574 p) (ec59007_1931_1_1856 p)

private theorem ec59007_1931_1_1874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_947 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_590) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_590 (ec59007_1931_1_947 p) (ec59007_1931_1_1574 p) (ec59007_1931_1_1856 p)

private theorem ec59007_1931_1_1879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_741 (ec59007_1931_1_549 p) (ec59007_1931_1_1652 p) (ec59007_1931_1_1855 p)

private theorem ec59007_1931_1_1880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_549 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_741 (ec59007_1931_1_549 p) (ec59007_1931_1_1652 p) (ec59007_1931_1_1855 p)

private theorem ec59007_1931_1_1881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_741 (ec59007_1931_1_1652 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_741 (ec59007_1931_1_549 p) (ec59007_1931_1_1652 p) (ec59007_1931_1_1855 p)

private theorem ec59007_1931_1_1882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_947 p))) (Nat.mul (nat_lit 65536) ec59007_1931_1_981) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p (ec59007_1931_1_947 p) ec59007_1931_1_981 (nat_lit 65536) (ec59007_1931_1_1874 p)

private theorem ec59007_1931_1_1883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_549 p) ec59007_1931_1_992 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_947 p) (ec59007_1931_1_549 p)) (Nat.add ec59007_1931_1_979 ec59007_1931_1_992) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p (ec59007_1931_1_947 p) (ec59007_1931_1_549 p) ec59007_1931_1_979 ec59007_1931_1_992 (ec59007_1931_1_1872 p)

private theorem ec59007_1931_1_1887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_401 p) ec59007_1931_1_150) ec59007_1931_1_1242 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_401 p) ec59007_1931_1_150) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1136 ec59007_1931_1_1242) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1675 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_401 p) ec59007_1931_1_150) ec59007_1931_1_1136 ec59007_1931_1_1242 (ec59007_1931_1_1871 p)

private theorem ec59007_1931_1_1888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_579 (ec59007_1931_1_1562 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_579 (ec59007_1931_1_1106 p) (ec59007_1931_1_1562 p) (ec59007_1931_1_1873 p)

private theorem ec59007_1931_1_1889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_1106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_579) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_579 (ec59007_1931_1_1106 p) (ec59007_1931_1_1562 p) (ec59007_1931_1_1873 p)

private theorem ec59007_1931_1_1890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_1106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_579) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_579 (ec59007_1931_1_1106 p) (ec59007_1931_1_1562 p) (ec59007_1931_1_1873 p)

private theorem ec59007_1931_1_1893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_427 p) (ec59007_1931_1_192 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1041 ec59007_1931_1_1024) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1800 p (ec59007_1931_1_1796 p)

private theorem ec59007_1931_1_1894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1041 ec59007_1931_1_1024) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1893 p (ec59007_1931_1_349 p)

private theorem ec59007_1931_1_1895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_978 p) ec59007_1931_1_1172 → @LT.lt Real Real.instLT (ec59007_1931_1_951 p) (ec59007_1931_1_978 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_988 ec59007_1931_1_1172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1634 p (ec59007_1931_1_951 p) (ec59007_1931_1_978 p) ec59007_1931_1_988 ec59007_1931_1_1172 (ec59007_1931_1_1882 p)

private theorem ec59007_1931_1_1898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_392 p) ec59007_1931_1_1306 → @Eq Real (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1125 ec59007_1931_1_1306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) ec59007_1931_1_1125 ec59007_1931_1_1306 (ec59007_1931_1_1880 p)

private theorem ec59007_1931_1_1899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_1095 p) ec59007_1931_1_1279 → @Eq Real (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_972 ec59007_1931_1_1279) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) ec59007_1931_1_972 ec59007_1931_1_1279 (ec59007_1931_1_1890 p)

private theorem ec59007_1931_1_1903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_568) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_568 (ec59007_1931_1_936 p) (ec59007_1931_1_1552 p) (ec59007_1931_1_1888 p)

private theorem ec59007_1931_1_1904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_568 (ec59007_1931_1_1552 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_568 (ec59007_1931_1_936 p) (ec59007_1931_1_1552 p) (ec59007_1931_1_1888 p)

private theorem ec59007_1931_1_1905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_568) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_568 (ec59007_1931_1_936 p) (ec59007_1931_1_1552 p) (ec59007_1931_1_1888 p)

private theorem ec59007_1931_1_1906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_947 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_716) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_716 (ec59007_1931_1_947 p) (ec59007_1931_1_1620 p) (ec59007_1931_1_1881 p)

private theorem ec59007_1931_1_1907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_716 (ec59007_1931_1_1620 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_716 (ec59007_1931_1_947 p) (ec59007_1931_1_1620 p) (ec59007_1931_1_1881 p)

private theorem ec59007_1931_1_1908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_947 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_716) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_716 (ec59007_1931_1_947 p) (ec59007_1931_1_1620 p) (ec59007_1931_1_1881 p)

private theorem ec59007_1931_1_1909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 365072220159999)) ec59007_1931_1_1297) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1297 Bool.false (nat_lit 365072220159999) (ec59007_1931_1_1894 p)

private theorem ec59007_1931_1_1914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_150 ec59007_1931_1_723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_936 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_959 ec59007_1931_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p (ec59007_1931_1_936 p) ec59007_1931_1_150 ec59007_1931_1_959 ec59007_1931_1_723 (ec59007_1931_1_1903 p)

private theorem ec59007_1931_1_1916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_911 p) ec59007_1931_1_1200 → @Eq Real (ec59007_1931_1_936 p) (ec59007_1931_1_911 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_966 ec59007_1931_1_1200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_936 p) (ec59007_1931_1_911 p) ec59007_1931_1_966 ec59007_1931_1_1200 (ec59007_1931_1_1905 p)

private theorem ec59007_1931_1_1920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_565 (ec59007_1931_1_1545 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_565 (ec59007_1931_1_393 p) (ec59007_1931_1_1545 p) (ec59007_1931_1_1904 p)

private theorem ec59007_1931_1_1921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_393 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_565) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_565 (ec59007_1931_1_393 p) (ec59007_1931_1_1545 p) (ec59007_1931_1_1904 p)

private theorem ec59007_1931_1_1922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_565) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_565 (ec59007_1931_1_393 p) (ec59007_1931_1_1545 p) (ec59007_1931_1_1904 p)

private theorem ec59007_1931_1_1923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1300 ec59007_1931_1_1308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1300 ec59007_1931_1_1308 Bool.false Bool.false (ec59007_1931_1_1909 p)

private theorem ec59007_1931_1_1925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_549 p) ec59007_1931_1_1126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_947 p) (ec59007_1931_1_549 p)) (Nat.add ec59007_1931_1_1117 ec59007_1931_1_1126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_947 p) (ec59007_1931_1_549 p) ec59007_1931_1_1117 ec59007_1931_1_1126 (ec59007_1931_1_1906 p)

private theorem ec59007_1931_1_1926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_883 p) ec59007_1931_1_413) ec59007_1931_1_1185 → @LE.le Real Real.instLE (ec59007_1931_1_947 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_883 p) ec59007_1931_1_413) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1119 ec59007_1931_1_1185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_947 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_883 p) ec59007_1931_1_413) ec59007_1931_1_1119 ec59007_1931_1_1185 (ec59007_1931_1_1908 p)

private theorem ec59007_1931_1_1927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_170 p) ec59007_1931_1_941 → @LE.le Real Real.instLE (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_953 ec59007_1931_1_941) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1633 p (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) ec59007_1931_1_953 ec59007_1931_1_941 (ec59007_1931_1_1921 p)

private theorem ec59007_1931_1_1928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_1106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_705) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_705 (ec59007_1931_1_1106 p) (ec59007_1931_1_1612 p) (ec59007_1931_1_1907 p)

private theorem ec59007_1931_1_1929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_1106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_705) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_705 (ec59007_1931_1_1106 p) (ec59007_1931_1_1612 p) (ec59007_1931_1_1907 p)

private theorem ec59007_1931_1_1930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_705 (ec59007_1931_1_1612 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_705 (ec59007_1931_1_1106 p) (ec59007_1931_1_1612 p) (ec59007_1931_1_1907 p)

private theorem ec59007_1931_1_1935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_552 (ec59007_1931_1_1537 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_552 (ec59007_1931_1_170 p) (ec59007_1931_1_1537 p) (ec59007_1931_1_1920 p)

private theorem ec59007_1931_1_1936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_170 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_552 (ec59007_1931_1_170 p) (ec59007_1931_1_1537 p) (ec59007_1931_1_1920 p)

private theorem ec59007_1931_1_1937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_170 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_552 (ec59007_1931_1_170 p) (ec59007_1931_1_1537 p) (ec59007_1931_1_1920 p)

private theorem ec59007_1931_1_1941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_1106 p) ec59007_1931_1_973 → @LT.lt Real Real.instLT (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_942 ec59007_1931_1_973) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1634 p (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) ec59007_1931_1_942 ec59007_1931_1_973 (ec59007_1931_1_1936 p)

private theorem ec59007_1931_1_1944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_124 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_542 (ec59007_1931_1_124 p) (ec59007_1931_1_1533 p) (ec59007_1931_1_1935 p)

private theorem ec59007_1931_1_1945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_542 (ec59007_1931_1_1533 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_542 (ec59007_1931_1_124 p) (ec59007_1931_1_1533 p) (ec59007_1931_1_1935 p)

private theorem ec59007_1931_1_1946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_542 (ec59007_1931_1_124 p) (ec59007_1931_1_1533 p) (ec59007_1931_1_1935 p)

private theorem ec59007_1931_1_1947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_1095 p) ec59007_1931_1_1377 → @Eq Real (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1114 ec59007_1931_1_1377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) ec59007_1931_1_1114 ec59007_1931_1_1377 (ec59007_1931_1_1929 p)

private theorem ec59007_1931_1_1951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p))) (Nat.mul (nat_lit 2) ec59007_1931_1_1058) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_1931_1_1058) ec59007_1931_1_959)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1710 p (ec59007_1931_1_1903 p)

private theorem ec59007_1931_1_1952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_698 (ec59007_1931_1_1606 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_698 (ec59007_1931_1_393 p) (ec59007_1931_1_1606 p) (ec59007_1931_1_1930 p)

private theorem ec59007_1931_1_1953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_393 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_698) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_698 (ec59007_1931_1_393 p) (ec59007_1931_1_1606 p) (ec59007_1931_1_1930 p)

private theorem ec59007_1931_1_1955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_395 p) ec59007_1931_1_899 → @LE.le Real Real.instLE (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_937 ec59007_1931_1_899) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1633 p (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) ec59007_1931_1_937 ec59007_1931_1_899 (ec59007_1931_1_1944 p)

private theorem ec59007_1931_1_1956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_692 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_533) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_533 (ec59007_1931_1_692 p) (ec59007_1931_1_1523 p) (ec59007_1931_1_1945 p)

private theorem ec59007_1931_1_1957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_533 (ec59007_1931_1_1523 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_533 (ec59007_1931_1_692 p) (ec59007_1931_1_1523 p) (ec59007_1931_1_1945 p)

private theorem ec59007_1931_1_1958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_692 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_533) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_533 (ec59007_1931_1_692 p) (ec59007_1931_1_1523 p) (ec59007_1931_1_1945 p)

private theorem ec59007_1931_1_1963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_170 p) ec59007_1931_1_1093 → @LE.le Real Real.instLE (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1109 ec59007_1931_1_1093) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) ec59007_1931_1_1109 ec59007_1931_1_1093 (ec59007_1931_1_1953 p)

private theorem ec59007_1931_1_1964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_124 p) ec59007_1931_1_935 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_692 p) (ec59007_1931_1_124 p)) (Nat.add ec59007_1931_1_927 ec59007_1931_1_935) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p (ec59007_1931_1_692 p) (ec59007_1931_1_124 p) ec59007_1931_1_927 ec59007_1931_1_935 (ec59007_1931_1_1958 p)

private theorem ec59007_1931_1_1965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_634 p) ec59007_1931_1_864 → @Eq Real (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_923 ec59007_1931_1_864) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) ec59007_1931_1_923 ec59007_1931_1_864 (ec59007_1931_1_1956 p)

private theorem ec59007_1931_1_1966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_517 (ec59007_1931_1_1508 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_517 (ec59007_1931_1_754 p) (ec59007_1931_1_1508 p) (ec59007_1931_1_1957 p)

private theorem ec59007_1931_1_1967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_754 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_517 (ec59007_1931_1_754 p) (ec59007_1931_1_1508 p) (ec59007_1931_1_1957 p)

private theorem ec59007_1931_1_1968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_754 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_517 (ec59007_1931_1_754 p) (ec59007_1931_1_1508 p) (ec59007_1931_1_1957 p)

private theorem ec59007_1931_1_1969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_695 (ec59007_1931_1_1603 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_695 (ec59007_1931_1_58 p) (ec59007_1931_1_1603 p) (ec59007_1931_1_1952 p)

private theorem ec59007_1931_1_1976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_728 p) ec59007_1931_1_1232 → @Eq Real (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_919 ec59007_1931_1_1232) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) ec59007_1931_1_919 ec59007_1931_1_1232 (ec59007_1931_1_1967 p)

private theorem ec59007_1931_1_1977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_510 (ec59007_1931_1_1489 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_510 ec59007_1931_1_526 (ec59007_1931_1_1489 p) (ec59007_1931_1_1966 p)

private theorem ec59007_1931_1_1978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_526 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_510 ec59007_1931_1_526 (ec59007_1931_1_1489 p) (ec59007_1931_1_1966 p)

private theorem ec59007_1931_1_1979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_526) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_510) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_510 ec59007_1931_1_526 (ec59007_1931_1_1489 p) (ec59007_1931_1_1966 p)

private theorem ec59007_1931_1_1987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_119 p) ec59007_1931_1_1012 → @LE.le Real Real.instLE ec59007_1931_1_526 (ec59007_1931_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_907 ec59007_1931_1_1012) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1633 p ec59007_1931_1_526 (ec59007_1931_1_119 p) ec59007_1931_1_907 ec59007_1931_1_1012 (ec59007_1931_1_1979 p)

private theorem ec59007_1931_1_1988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_687 (ec59007_1931_1_1598 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_687 (ec59007_1931_1_399 p) (ec59007_1931_1_1598 p) (ec59007_1931_1_1969 p)

private theorem ec59007_1931_1_1990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_399 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_687) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_687 (ec59007_1931_1_399 p) (ec59007_1931_1_1598 p) (ec59007_1931_1_1969 p)

private theorem ec59007_1931_1_1991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_496 (ec59007_1931_1_1478 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_496 (ec59007_1931_1_395 p) (ec59007_1931_1_1478 p) (ec59007_1931_1_1977 p)

private theorem ec59007_1931_1_1992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_395 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_496 (ec59007_1931_1_395 p) (ec59007_1931_1_1478 p) (ec59007_1931_1_1977 p)

private theorem ec59007_1931_1_1993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_395 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_496 (ec59007_1931_1_395 p) (ec59007_1931_1_1478 p) (ec59007_1931_1_1977 p)

private theorem ec59007_1931_1_1998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_110 p) ec59007_1931_1_897 → @Eq Real (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_895 ec59007_1931_1_897) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) ec59007_1931_1_895 ec59007_1931_1_897 (ec59007_1931_1_1993 p)

private theorem ec59007_1931_1_1999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec59007_1931_1_1058) ec59007_1931_1_959)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1951 p (ec59007_1931_1_1739 p)

private theorem ec59007_1931_1_2000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (Nat.add (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec59007_1931_1_1058) ec59007_1931_1_959)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1999 p (nat_lit 0)

private theorem ec59007_1931_1_2001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) s → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2000 p ((by decide +kernel))

private theorem ec59007_1931_1_2002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) Bool.true → @LE.le Real Real.instLE (ec59007_1931_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_1931_1_877 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2001 p Bool.true

private theorem ec59007_1931_1_2003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_485 (ec59007_1931_1_1468 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_485 (ec59007_1931_1_45 p) (ec59007_1931_1_1468 p) (ec59007_1931_1_1991 p)

private theorem ec59007_1931_1_2004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_485) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_485 (ec59007_1931_1_45 p) (ec59007_1931_1_1468 p) (ec59007_1931_1_1991 p)

private theorem ec59007_1931_1_2005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_485) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_485 (ec59007_1931_1_45 p) (ec59007_1931_1_1468 p) (ec59007_1931_1_1991 p)

private theorem ec59007_1931_1_2008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_685 (ec59007_1931_1_1594 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_685 (ec59007_1931_1_170 p) (ec59007_1931_1_1594 p) (ec59007_1931_1_1988 p)

private theorem ec59007_1931_1_2009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_170 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_685 (ec59007_1931_1_170 p) (ec59007_1931_1_1594 p) (ec59007_1931_1_1988 p)

private theorem ec59007_1931_1_2010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_170 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_685) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_685 (ec59007_1931_1_170 p) (ec59007_1931_1_1594 p) (ec59007_1931_1_1988 p)

private theorem ec59007_1931_1_2014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec59007_1931_1_45 p)) (Nat.mul (nat_lit 4) ec59007_1931_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1630 p (ec59007_1931_1_45 p) ec59007_1931_1_884 (nat_lit 4) (ec59007_1931_1_2004 p)

private theorem ec59007_1931_1_2015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 90) (ec59007_1931_1_45 p))) (Nat.mul (nat_lit 90) ec59007_1931_1_891) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p (ec59007_1931_1_45 p) ec59007_1931_1_891 (nat_lit 90) (ec59007_1931_1_2005 p)

private theorem ec59007_1931_1_2016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_44 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_474 (ec59007_1931_1_44 p) (ec59007_1931_1_1456 p) (ec59007_1931_1_2003 p)

private theorem ec59007_1931_1_2017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_474 (ec59007_1931_1_1456 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_474 (ec59007_1931_1_44 p) (ec59007_1931_1_1456 p) (ec59007_1931_1_2003 p)

private theorem ec59007_1931_1_2018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_44 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_474 (ec59007_1931_1_44 p) (ec59007_1931_1_1456 p) (ec59007_1931_1_2003 p)

private theorem ec59007_1931_1_2020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_393 p) ec59007_1931_1_950 → @Eq Real (ec59007_1931_1_393 p) (ec59007_1931_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_900 ec59007_1931_1_950) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p (ec59007_1931_1_113 p) (ec59007_1931_1_393 p) ec59007_1931_1_900 ec59007_1931_1_950 (ec59007_1931_1_2015 p)

private theorem ec59007_1931_1_2021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1931_1_44 p))) (Nat.mul (nat_lit 1000) ec59007_1931_1_878) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p (ec59007_1931_1_44 p) ec59007_1931_1_878 (nat_lit 1000) (ec59007_1931_1_2018 p)

private theorem ec59007_1931_1_2027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_455 (ec59007_1931_1_1432 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_455 (ec59007_1931_1_634 p) (ec59007_1931_1_1432 p) (ec59007_1931_1_2017 p)

private theorem ec59007_1931_1_2028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_634 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_455) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_455 (ec59007_1931_1_634 p) (ec59007_1931_1_1432 p) (ec59007_1931_1_2017 p)

private theorem ec59007_1931_1_2029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_634 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_455) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_455 (ec59007_1931_1_634 p) (ec59007_1931_1_1432 p) (ec59007_1931_1_2017 p)

private theorem ec59007_1931_1_2030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_1106 p) ec59007_1931_1_1112 → @LT.lt Real Real.instLT (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1092 ec59007_1931_1_1112) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1675 p (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) ec59007_1931_1_1092 ec59007_1931_1_1112 (ec59007_1931_1_2009 p)

private theorem ec59007_1931_1_2031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_677 (ec59007_1931_1_1590 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_677 (ec59007_1931_1_124 p) (ec59007_1931_1_1590 p) (ec59007_1931_1_2008 p)

private theorem ec59007_1931_1_2032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_124 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_677) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_677 (ec59007_1931_1_124 p) (ec59007_1931_1_1590 p) (ec59007_1931_1_2008 p)

private theorem ec59007_1931_1_2033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_124 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_677) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_677 (ec59007_1931_1_124 p) (ec59007_1931_1_1590 p) (ec59007_1931_1_2008 p)

private theorem ec59007_1931_1_2034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_394 p) ec59007_1931_1_850 → @Eq Real (ec59007_1931_1_394 p) (ec59007_1931_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_886 ec59007_1931_1_850) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p (ec59007_1931_1_94 p) (ec59007_1931_1_394 p) ec59007_1931_1_886 ec59007_1931_1_850 (ec59007_1931_1_2021 p)

private theorem ec59007_1931_1_2037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_430) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_430 (ec59007_1931_1_394 p) (ec59007_1931_1_1404 p) (ec59007_1931_1_2027 p)

private theorem ec59007_1931_1_2038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_430 (ec59007_1931_1_1404 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_430 (ec59007_1931_1_394 p) (ec59007_1931_1_1404 p) (ec59007_1931_1_2027 p)

private theorem ec59007_1931_1_2039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_430) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_430 (ec59007_1931_1_394 p) (ec59007_1931_1_1404 p) (ec59007_1931_1_2027 p)

private theorem ec59007_1931_1_2040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_598 p) ec59007_1931_1_1205 → @Eq Real (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_866 ec59007_1931_1_1205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) ec59007_1931_1_866 ec59007_1931_1_1205 (ec59007_1931_1_2029 p)

private theorem ec59007_1931_1_2046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_395 p) ec59007_1931_1_1081 → @LE.le Real Real.instLE (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1088 ec59007_1931_1_1081) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) ec59007_1931_1_1088 ec59007_1931_1_1081 (ec59007_1931_1_2032 p)

private theorem ec59007_1931_1_2047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_45 p) ec59007_1931_1_884 → @Eq Real (ec59007_1931_1_45 p) (ec59007_1931_1_394 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_858 ec59007_1931_1_884) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p (ec59007_1931_1_394 p) (ec59007_1931_1_45 p) ec59007_1931_1_858 ec59007_1931_1_884 (ec59007_1931_1_2039 p)

private theorem ec59007_1931_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_415 (ec59007_1931_1_403 p) (ec59007_1931_1_1348 p) (ec59007_1931_1_2038 p)

private theorem ec59007_1931_1_2050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_415 (ec59007_1931_1_1348 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_415 (ec59007_1931_1_403 p) (ec59007_1931_1_1348 p) (ec59007_1931_1_2038 p)

private theorem ec59007_1931_1_2051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_403 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_415 (ec59007_1931_1_403 p) (ec59007_1931_1_1348 p) (ec59007_1931_1_2038 p)

private theorem ec59007_1931_1_2052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_947 p) (ec59007_1931_1_549 p)) (Nat.add ec59007_1931_1_979 ec59007_1931_1_992) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1883 p (ec59007_1931_1_1857 p)

private theorem ec59007_1931_1_2056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_692 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_667) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_667 (ec59007_1931_1_692 p) (ec59007_1931_1_1584 p) (ec59007_1931_1_2031 p)

private theorem ec59007_1931_1_2057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_692 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_667) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_667 (ec59007_1931_1_692 p) (ec59007_1931_1_1584 p) (ec59007_1931_1_2031 p)

private theorem ec59007_1931_1_2058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_667 (ec59007_1931_1_1584 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_667 (ec59007_1931_1_692 p) (ec59007_1931_1_1584 p) (ec59007_1931_1_2031 p)

private theorem ec59007_1931_1_2060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_150 ec59007_1931_1_723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_838 ec59007_1931_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p (ec59007_1931_1_403 p) ec59007_1931_1_150 ec59007_1931_1_838 ec59007_1931_1_723 (ec59007_1931_1_2049 p)

private theorem ec59007_1931_1_2061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_445 p) ec59007_1931_1_830 → @Eq Real (ec59007_1931_1_445 p) (ec59007_1931_1_403 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_835 ec59007_1931_1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p (ec59007_1931_1_403 p) (ec59007_1931_1_445 p) ec59007_1931_1_835 ec59007_1931_1_830 (ec59007_1931_1_2051 p)

private theorem ec59007_1931_1_2062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_445 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_397 (ec59007_1931_1_445 p) (ec59007_1931_1_1295 p) (ec59007_1931_1_2050 p)

private theorem ec59007_1931_1_2063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_397 (ec59007_1931_1_1295 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_397 (ec59007_1931_1_445 p) (ec59007_1931_1_1295 p) (ec59007_1931_1_2050 p)

private theorem ec59007_1931_1_2064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_445 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_397 (ec59007_1931_1_445 p) (ec59007_1931_1_1295 p) (ec59007_1931_1_2050 p)

private theorem ec59007_1931_1_2070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_124 p) ec59007_1931_1_1089 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_692 p) (ec59007_1931_1_124 p)) (Nat.add ec59007_1931_1_1087 ec59007_1931_1_1089) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_692 p) (ec59007_1931_1_124 p) ec59007_1931_1_1087 ec59007_1931_1_1089 (ec59007_1931_1_2057 p)

private theorem ec59007_1931_1_2071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_634 p) ec59007_1931_1_1069 → @Eq Real (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1086 ec59007_1931_1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) ec59007_1931_1_1086 ec59007_1931_1_1069 (ec59007_1931_1_2056 p)

private theorem ec59007_1931_1_2072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_44 p) ec59007_1931_1_872 → @LE.le Real Real.instLE (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_827 ec59007_1931_1_872) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1633 p (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) ec59007_1931_1_827 ec59007_1931_1_872 (ec59007_1931_1_2062 p)

private theorem ec59007_1931_1_2073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_366 (ec59007_1931_1_401 p) (ec59007_1931_1_1229 p) (ec59007_1931_1_2063 p)

private theorem ec59007_1931_1_2074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_366 (ec59007_1931_1_1229 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_366 (ec59007_1931_1_401 p) (ec59007_1931_1_1229 p) (ec59007_1931_1_2063 p)

private theorem ec59007_1931_1_2075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_401 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_366) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_366 (ec59007_1931_1_401 p) (ec59007_1931_1_1229 p) (ec59007_1931_1_2063 p)

private theorem ec59007_1931_1_2078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_754 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_661) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_661 (ec59007_1931_1_754 p) (ec59007_1931_1_1577 p) (ec59007_1931_1_2058 p)

private theorem ec59007_1931_1_2079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_661 (ec59007_1931_1_1577 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_661 (ec59007_1931_1_754 p) (ec59007_1931_1_1577 p) (ec59007_1931_1_2058 p)

private theorem ec59007_1931_1_2084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_356 (ec59007_1931_1_1157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_356 (ec59007_1931_1_432 p) (ec59007_1931_1_1157 p) (ec59007_1931_1_2074 p)

private theorem ec59007_1931_1_2085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_356) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_356 (ec59007_1931_1_432 p) (ec59007_1931_1_1157 p) (ec59007_1931_1_2074 p)

private theorem ec59007_1931_1_2086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_356) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_356 (ec59007_1931_1_432 p) (ec59007_1931_1_1157 p) (ec59007_1931_1_2074 p)

private theorem ec59007_1931_1_2087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_432 p) ec59007_1931_1_794 → @Eq Real (ec59007_1931_1_432 p) (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_812 ec59007_1931_1_794) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p (ec59007_1931_1_401 p) (ec59007_1931_1_432 p) ec59007_1931_1_812 ec59007_1931_1_794 (ec59007_1931_1_2075 p)

private theorem ec59007_1931_1_2093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_728 p) ec59007_1931_1_1337 → @Eq Real (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1084 ec59007_1931_1_1337) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) ec59007_1931_1_1084 ec59007_1931_1_1337 (ec59007_1931_1_2078 p)

private theorem ec59007_1931_1_2094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_326 (ec59007_1931_1_423 p) (ec59007_1931_1_1050 p) (ec59007_1931_1_2084 p)

private theorem ec59007_1931_1_2095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_326) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_326 (ec59007_1931_1_423 p) (ec59007_1931_1_1050 p) (ec59007_1931_1_2084 p)

private theorem ec59007_1931_1_2096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_326 (ec59007_1931_1_1050 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_326 (ec59007_1931_1_423 p) (ec59007_1931_1_1050 p) (ec59007_1931_1_2084 p)

private theorem ec59007_1931_1_2097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_132 p) ec59007_1931_1_1034 → @LE.le Real Real.instLE (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_797 ec59007_1931_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1633 p (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) ec59007_1931_1_797 ec59007_1931_1_1034 (ec59007_1931_1_2086 p)

private theorem ec59007_1931_1_2098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_638 (ec59007_1931_1_1575 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_638 (ec59007_1931_1_395 p) (ec59007_1931_1_1575 p) (ec59007_1931_1_2079 p)

private theorem ec59007_1931_1_2100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_395 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_638) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_638 (ec59007_1931_1_395 p) (ec59007_1931_1_1575 p) (ec59007_1931_1_2079 p)

private theorem ec59007_1931_1_2101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1300 ec59007_1931_1_1308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1923 p (ec59007_1931_1_1870 p)

private theorem ec59007_1931_1_2106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_307 ec59007_1931_1_52 (ec59007_1931_1_956 p) (ec59007_1931_1_2096 p)

private theorem ec59007_1931_1_2107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_307 (ec59007_1931_1_956 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_307 ec59007_1931_1_52 (ec59007_1931_1_956 p) (ec59007_1931_1_2096 p)

private theorem ec59007_1931_1_2108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_307) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_307 ec59007_1931_1_52 (ec59007_1931_1_956 p) (ec59007_1931_1_2096 p)

private theorem ec59007_1931_1_2110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_1931_1_526 (ec59007_1931_1_119 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_907 ec59007_1931_1_1012) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1987 p (ec59007_1931_1_1818 p)

private theorem ec59007_1931_1_2111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_947 p) (ec59007_1931_1_549 p)) (Nat.add ec59007_1931_1_1117 ec59007_1931_1_1126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1925 p (ec59007_1931_1_1879 p)

private theorem ec59007_1931_1_2116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1931_1_52)) (Nat.mul (nat_lit 10) ec59007_1931_1_776) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p ec59007_1931_1_52 ec59007_1931_1_776 (nat_lit 10) (ec59007_1931_1_2106 p)

private theorem ec59007_1931_1_2117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_52) (Nat.mul (nat_lit 256) ec59007_1931_1_777) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1630 p ec59007_1931_1_52 ec59007_1931_1_777 (nat_lit 256) (ec59007_1931_1_2108 p)

private theorem ec59007_1931_1_2118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_243) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_243 ec59007_1931_1_48 (ec59007_1931_1_880 p) (ec59007_1931_1_2107 p)

private theorem ec59007_1931_1_2119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_243 (ec59007_1931_1_880 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_243 ec59007_1931_1_48 (ec59007_1931_1_880 p) (ec59007_1931_1_2107 p)

private theorem ec59007_1931_1_2120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_243) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_243 ec59007_1931_1_48 (ec59007_1931_1_880 p) (ec59007_1931_1_2107 p)

private theorem ec59007_1931_1_2121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_619 (ec59007_1931_1_45 p) (ec59007_1931_1_1572 p) (ec59007_1931_1_2098 p)

private theorem ec59007_1931_1_2122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_619 (ec59007_1931_1_1572 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_619 (ec59007_1931_1_45 p) (ec59007_1931_1_1572 p) (ec59007_1931_1_2098 p)

private theorem ec59007_1931_1_2124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_907 ec59007_1931_1_1012) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2110 p (ec59007_1931_1_1580 p)

private theorem ec59007_1931_1_2129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_48) (Nat.mul (nat_lit 1) ec59007_1931_1_766) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1630 p ec59007_1931_1_48 ec59007_1931_1_766 (nat_lit 1) (ec59007_1931_1_2120 p)

private theorem ec59007_1931_1_2130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1931_1_48)) (Nat.mul (nat_lit 10) ec59007_1931_1_767) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p ec59007_1931_1_48 ec59007_1931_1_767 (nat_lit 10) (ec59007_1931_1_2118 p)

private theorem ec59007_1931_1_2131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_190 (ec59007_1931_1_773 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_190 (ec59007_1931_1_116 p) (ec59007_1931_1_773 p) (ec59007_1931_1_2119 p)

private theorem ec59007_1931_1_2132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_116 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_190) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_190 (ec59007_1931_1_116 p) (ec59007_1931_1_773 p) (ec59007_1931_1_2119 p)

private theorem ec59007_1931_1_2133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_190) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_190 (ec59007_1931_1_116 p) (ec59007_1931_1_773 p) (ec59007_1931_1_2119 p)

private theorem ec59007_1931_1_2134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_50 ec59007_1931_1_1005 → @Eq Real ec59007_1931_1_50 ec59007_1931_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_792 ec59007_1931_1_1005) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p ec59007_1931_1_96 ec59007_1931_1_50 ec59007_1931_1_792 ec59007_1931_1_1005 (ec59007_1931_1_2116 p)

private theorem ec59007_1931_1_2135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1262) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1262 Bool.false (nat_lit 196607) (ec59007_1931_1_2124 p)

private theorem ec59007_1931_1_2140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_44 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_604 (ec59007_1931_1_44 p) (ec59007_1931_1_1568 p) (ec59007_1931_1_2122 p)

private theorem ec59007_1931_1_2142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_604 (ec59007_1931_1_1568 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_604 (ec59007_1931_1_44 p) (ec59007_1931_1_1568 p) (ec59007_1931_1_2122 p)

private theorem ec59007_1931_1_2143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_391) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_128 ec59007_1931_1_391 (ec59007_1931_1_609 p) (ec59007_1931_1_2131 p)

private theorem ec59007_1931_1_2144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_128 ec59007_1931_1_391 (ec59007_1931_1_609 p) (ec59007_1931_1_2131 p)

private theorem ec59007_1931_1_2145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_128 (ec59007_1931_1_609 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_128 ec59007_1931_1_391 (ec59007_1931_1_609 p) (ec59007_1931_1_2131 p)

private theorem ec59007_1931_1_2146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_52 ec59007_1931_1_777 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_106 ec59007_1931_1_52) (Nat.add ec59007_1931_1_780 ec59007_1931_1_777) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p ec59007_1931_1_106 ec59007_1931_1_52 ec59007_1931_1_780 ec59007_1931_1_777 (ec59007_1931_1_2129 p)

private theorem ec59007_1931_1_2151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_45 p) ec59007_1931_1_884 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_116 p) (ec59007_1931_1_45 p)) (Nat.add ec59007_1931_1_757 ec59007_1931_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p (ec59007_1931_1_116 p) (ec59007_1931_1_45 p) ec59007_1931_1_757 ec59007_1931_1_884 (ec59007_1931_1_2133 p)

private theorem ec59007_1931_1_2152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_50) ec59007_1931_1_1008 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_108 ec59007_1931_1_50)) (Nat.add ec59007_1931_1_779 ec59007_1931_1_1008) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1931_1_1624 p) ec59007_1931_1_108 ec59007_1931_1_50 ec59007_1931_1_779 ec59007_1931_1_1008 (ec59007_1931_1_2130 p)

private theorem ec59007_1931_1_2153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_754 p) ec59007_1931_1_914 → @Eq Real (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_762 ec59007_1931_1_914) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) ec59007_1931_1_762 ec59007_1931_1_914 (ec59007_1931_1_2132 p)

private theorem ec59007_1931_1_2155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_942 ec59007_1931_1_973) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1941 p (ec59007_1931_1_1889 p)

private theorem ec59007_1931_1_2157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_526 ec59007_1931_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_998 ec59007_1931_1_910) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1852 p (ec59007_1931_1_1978 p)

private theorem ec59007_1931_1_2158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_452 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_59 (ec59007_1931_1_452 p) ec59007_1931_1_385 (ec59007_1931_1_2145 p)

private theorem ec59007_1931_1_2159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (ec59007_1931_1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_59 (ec59007_1931_1_452 p) ec59007_1931_1_385 (ec59007_1931_1_2145 p)

private theorem ec59007_1931_1_2160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_59 ec59007_1931_1_385 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_59 (ec59007_1931_1_452 p) ec59007_1931_1_385 (ec59007_1931_1_2145 p)

private theorem ec59007_1931_1_2161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_998 ec59007_1931_1_910) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2157 p ec59007_1931_1_697

private theorem ec59007_1931_1_2163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1931_1_391) (Nat.mul (nat_lit 100) ec59007_1931_1_753) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1630 p ec59007_1931_1_391 ec59007_1931_1_753 (nat_lit 100) (ec59007_1931_1_2144 p)

private theorem ec59007_1931_1_2164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1931_1_391)) (Nat.mul (nat_lit 594) ec59007_1931_1_751) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1629 p ec59007_1931_1_391 ec59007_1931_1_751 (nat_lit 594) (ec59007_1931_1_2143 p)

private theorem ec59007_1931_1_2165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_48 ec59007_1931_1_766 → @Eq Real ec59007_1931_1_48 ec59007_1931_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_751 ec59007_1931_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p ec59007_1931_1_391 ec59007_1931_1_48 ec59007_1931_1_751 ec59007_1931_1_766 (ec59007_1931_1_2143 p)

private theorem ec59007_1931_1_2171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_634 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_595 (ec59007_1931_1_634 p) (ec59007_1931_1_1561 p) (ec59007_1931_1_2142 p)

private theorem ec59007_1931_1_2172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_595 (ec59007_1931_1_1561 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_595 (ec59007_1931_1_634 p) (ec59007_1931_1_1561 p) (ec59007_1931_1_2142 p)

private theorem ec59007_1931_1_2173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_634 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_595) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_595 (ec59007_1931_1_634 p) (ec59007_1931_1_1561 p) (ec59007_1931_1_2142 p)

private theorem ec59007_1931_1_2174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 ec59007_1931_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p ec59007_1931_1_27 ec59007_1931_1_46 ec59007_1931_1_233 (ec59007_1931_1_2160 p)

private theorem ec59007_1931_1_2175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 ec59007_1931_1_27) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p ec59007_1931_1_27 ec59007_1931_1_46 ec59007_1931_1_233 (ec59007_1931_1_2160 p)

private theorem ec59007_1931_1_2176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p) ec59007_1931_1_27 ec59007_1931_1_233 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1623 p ec59007_1931_1_27 ec59007_1931_1_46 ec59007_1931_1_233 (ec59007_1931_1_2160 p)

private theorem ec59007_1931_1_2177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_446 p) ec59007_1931_1_784 → @Eq Real (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_742 ec59007_1931_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) ec59007_1931_1_742 ec59007_1931_1_784 (ec59007_1931_1_2158 p)

private theorem ec59007_1931_1_2178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_98 ec59007_1931_1_785 → @LE.le Real Real.instLE ec59007_1931_1_416 ec59007_1931_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_758 ec59007_1931_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1633 p ec59007_1931_1_416 ec59007_1931_1_98 ec59007_1931_1_758 ec59007_1931_1_785 (ec59007_1931_1_2164 p)

private theorem ec59007_1931_1_2179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1251 Bool.false (nat_lit 196607) (ec59007_1931_1_2161 p)

private theorem ec59007_1931_1_2188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_699 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1625 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 269375752548469733642188806817242868240)) (ec59007_1931_1_2176 p)

private theorem ec59007_1931_1_2189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 269375752548469733642188806817242868240) ec59007_1931_1_699 (ec59007_1931_1_1619 p)) ec59007_1931_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_699 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1622 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 269375752548469733642188806817242868240)) (ec59007_1931_1_2176 p)

private theorem ec59007_1931_1_2190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_239 ec59007_1931_1_1130 → @Eq Real ec59007_1931_1_46 ec59007_1931_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_719 ec59007_1931_1_1130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1631 p ec59007_1931_1_46 ec59007_1931_1_239 ec59007_1931_1_719 ec59007_1931_1_1130 (ec59007_1931_1_2175 p)

private theorem ec59007_1931_1_2191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1387 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1261 ec59007_1931_1_1387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1261 ec59007_1931_1_1387 Bool.false Bool.false (ec59007_1931_1_2179 p)

private theorem ec59007_1931_1_2198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_598 p) ec59007_1931_1_1303 → @Eq Real (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1071 ec59007_1931_1_1303) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) ec59007_1931_1_1071 ec59007_1931_1_1303 (ec59007_1931_1_2173 p)

private theorem ec59007_1931_1_2199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_953 ec59007_1931_1_941) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1927 p (ec59007_1931_1_1937 p)

private theorem ec59007_1931_1_2200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_953 ec59007_1931_1_941) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2199 p (ec59007_1931_1_1097 p)

private theorem ec59007_1931_1_2202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_580 (ec59007_1931_1_1557 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_580 (ec59007_1931_1_394 p) (ec59007_1931_1_1557 p) (ec59007_1931_1_2172 p)

private theorem ec59007_1931_1_2205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_1931_1_99)) (Nat.mul (nat_lit 18446744073709551616) ec59007_1931_1_704) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1637 p (nat_lit 18446744073709551616) (ec59007_1931_1_2188 p)

private theorem ec59007_1931_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1931_1_99) (Nat.mul (nat_lit 1048576) ec59007_1931_1_703) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1630 p ec59007_1931_1_99 ec59007_1931_1_703 (nat_lit 1048576) (ec59007_1931_1_2189 p)

private theorem ec59007_1931_1_2207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1931_1_99)) (Nat.mul (nat_lit 69) ec59007_1931_1_704) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1637 p (nat_lit 69) (ec59007_1931_1_2188 p)

private theorem ec59007_1931_1_2210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_877 p) ec59007_1931_1_1059 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_99 (ec59007_1931_1_877 p)) (Nat.add ec59007_1931_1_703 ec59007_1931_1_1059) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1628 p ec59007_1931_1_99 (ec59007_1931_1_877 p) ec59007_1931_1_703 ec59007_1931_1_1059 (ec59007_1931_1_2189 p)

private theorem ec59007_1931_1_2214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_797 ec59007_1931_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2097 p (ec59007_1931_1_1775 p)

private theorem ec59007_1931_1_2215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_797 ec59007_1931_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2214 p (ec59007_1931_1_635 p)

private theorem ec59007_1931_1_2220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1246 Bool.false (nat_lit 65535) (ec59007_1931_1_2200 p)

private theorem ec59007_1931_1_2224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add (nat_lit 0) ec59007_1931_1_703) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1634 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1931_1_99 (nat_lit 0) ec59007_1931_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1931_1_1624 p)) (ec59007_1931_1_2189 p)

private theorem ec59007_1931_1_2225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add (nat_lit 0) ec59007_1931_1_703) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2224 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1931_1_2226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_409 ec59007_1931_1_759 → @LT.lt Real Real.instLT ec59007_1931_1_156 ec59007_1931_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_722 ec59007_1931_1_759) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1634 p ec59007_1931_1_156 ec59007_1931_1_409 ec59007_1931_1_722 ec59007_1931_1_759 (ec59007_1931_1_2207 p)

private theorem ec59007_1931_1_2227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (ec59007_1931_1_401 p) ec59007_1931_1_813 → @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_727 ec59007_1931_1_813) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1634 p ec59007_1931_1_165 (ec59007_1931_1_401 p) ec59007_1931_1_727 ec59007_1931_1_813 (ec59007_1931_1_2205 p)

private theorem ec59007_1931_1_2235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 3650722201599606783)) ec59007_1931_1_1233) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1233 Bool.false (nat_lit 3650722201599606783) (ec59007_1931_1_2215 p)

private theorem ec59007_1931_1_2237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_403 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_570) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_570 (ec59007_1931_1_403 p) (ec59007_1931_1_1553 p) (ec59007_1931_1_2202 p)

private theorem ec59007_1931_1_2238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_570 (ec59007_1931_1_1553 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_570 (ec59007_1931_1_403 p) (ec59007_1931_1_1553 p) (ec59007_1931_1_2202 p)

private theorem ec59007_1931_1_2240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_343 p) ec59007_1931_1_46) (Nat.add ec59007_1931_1_1063 ec59007_1931_1_718) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1694 p (ec59007_1931_1_2174 p)

private theorem ec59007_1931_1_2241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 67343938137117433399588828855032508541)) ec59007_1931_1_725) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_725 Bool.true (nat_lit 67343938137117433399588828855032508541) (ec59007_1931_1_2225 p)

private theorem ec59007_1931_1_2251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1460 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1238 ec59007_1931_1_1460) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1238 ec59007_1931_1_1460 Bool.false Bool.true (ec59007_1931_1_2235 p)

private theorem ec59007_1931_1_2252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_150 ec59007_1931_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_1052 ec59007_1931_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_403 p) ec59007_1931_1_150 ec59007_1931_1_1052 ec59007_1931_1_837 (ec59007_1931_1_2237 p)

private theorem ec59007_1931_1_2255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_445 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_566) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_566 (ec59007_1931_1_445 p) (ec59007_1931_1_1547 p) (ec59007_1931_1_2238 p)

private theorem ec59007_1931_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_566 (ec59007_1931_1_1547 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_566 (ec59007_1931_1_445 p) (ec59007_1931_1_1547 p) (ec59007_1931_1_2238 p)

private theorem ec59007_1931_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_426 p) (ec59007_1931_1_452 p)) (Nat.add ec59007_1931_1_1040 ec59007_1931_1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1765 p (ec59007_1931_1_2159 p)

private theorem ec59007_1931_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_44 p) ec59007_1931_1_1074 → @LE.le Real Real.instLE (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1045 ec59007_1931_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) ec59007_1931_1_1045 ec59007_1931_1_1074 (ec59007_1931_1_2255 p)

private theorem ec59007_1931_1_2270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_99 (ec59007_1931_1_877 p)) (Nat.add ec59007_1931_1_703 ec59007_1931_1_1059) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2210 p (ec59007_1931_1_1724 p)

private theorem ec59007_1931_1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_692 p) (ec59007_1931_1_124 p)) (Nat.add ec59007_1931_1_927 ec59007_1931_1_935) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1964 p (ec59007_1931_1_1946 p)

private theorem ec59007_1931_1_2273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_553 (ec59007_1931_1_1536 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_553 (ec59007_1931_1_401 p) (ec59007_1931_1_1536 p) (ec59007_1931_1_2256 p)

private theorem ec59007_1931_1_2275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_553 (ec59007_1931_1_401 p) (ec59007_1931_1_1536 p) (ec59007_1931_1_2256 p)

private theorem ec59007_1931_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_423 p) (ec59007_1931_1_207 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1023 ec59007_1931_1_790) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1835 p (ec59007_1931_1_2095 p)

private theorem ec59007_1931_1_2281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1023 ec59007_1931_1_790) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2280 p (ec59007_1931_1_347 p)

private theorem ec59007_1931_1_2283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_150 ec59007_1931_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_401 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_1035 ec59007_1931_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_401 p) ec59007_1931_1_150 ec59007_1931_1_1035 ec59007_1931_1_837 (ec59007_1931_1_2275 p)

private theorem ec59007_1931_1_2287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_547 (ec59007_1931_1_1530 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_547 (ec59007_1931_1_432 p) (ec59007_1931_1_1530 p) (ec59007_1931_1_2273 p)

private theorem ec59007_1931_1_2288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_547) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_547 (ec59007_1931_1_432 p) (ec59007_1931_1_1530 p) (ec59007_1931_1_2273 p)

private theorem ec59007_1931_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1219 Bool.false (nat_lit 65535) (ec59007_1931_1_2281 p)

private theorem ec59007_1931_1_2291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_393 p) (ec59007_1931_1_113 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_900 ec59007_1931_1_950) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2020 p (ec59007_1931_1_1922 p)

private theorem ec59007_1931_1_2292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_900 ec59007_1931_1_950) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2291 p (ec59007_1931_1_314 p)

private theorem ec59007_1931_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1203 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1230 ec59007_1931_1_1203) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1230 ec59007_1931_1_1203 Bool.false Bool.false (ec59007_1931_1_2290 p)

private theorem ec59007_1931_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_132 p) ec59007_1931_1_1147 → @LE.le Real Real.instLE (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1020 ec59007_1931_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) ec59007_1931_1_1020 ec59007_1931_1_1147 (ec59007_1931_1_2288 p)

private theorem ec59007_1931_1_2297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_532 (ec59007_1931_1_162 p) (ec59007_1931_1_1524 p) (ec59007_1931_1_2287 p)

private theorem ec59007_1931_1_2298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_532 (ec59007_1931_1_1524 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_532 (ec59007_1931_1_162 p) (ec59007_1931_1_1524 p) (ec59007_1931_1_2287 p)

private theorem ec59007_1931_1_2299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_937 ec59007_1931_1_899) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1955 p (ec59007_1931_1_1992 p)

private theorem ec59007_1931_1_2300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_50 ec59007_1931_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_792 ec59007_1931_1_1005) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2134 p (ec59007_1931_1_1832 p)

private theorem ec59007_1931_1_2301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_792 ec59007_1931_1_1005) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2300 p ec59007_1931_1_146

private theorem ec59007_1931_1_2302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_937 ec59007_1931_1_899) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2299 p (ec59007_1931_1_1165 p)

private theorem ec59007_1931_1_2303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_972 ec59007_1931_1_1279) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1899 p (ec59007_1931_1_2052 p)

private theorem ec59007_1931_1_2304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1225 Bool.false (nat_lit 65535) (ec59007_1931_1_2292 p)

private theorem ec59007_1931_1_2305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_170 p) (ec59007_1931_1_1106 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1092 ec59007_1931_1_1112) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2030 p (ec59007_1931_1_1928 p)

private theorem ec59007_1931_1_2307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_108 ec59007_1931_1_50)) (Nat.add ec59007_1931_1_779 ec59007_1931_1_1008) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2152 p (ec59007_1931_1_1831 p)

private theorem ec59007_1931_1_2308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1208) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1208 Bool.false (nat_lit 196607) (ec59007_1931_1_2301 p)

private theorem ec59007_1931_1_2310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1212 Bool.false (nat_lit 65535) (ec59007_1931_1_2302 p)

private theorem ec59007_1931_1_2311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_48 ec59007_1931_1_916 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_162 p) ec59007_1931_1_48) (Nat.add ec59007_1931_1_1014 ec59007_1931_1_916) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_162 p) ec59007_1931_1_48 ec59007_1931_1_1014 ec59007_1931_1_916 (ec59007_1931_1_2297 p)

private theorem ec59007_1931_1_2313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_522) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_522 ec59007_1931_1_41 (ec59007_1931_1_1522 p) (ec59007_1931_1_2298 p)

private theorem ec59007_1931_1_2314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_522) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_522 ec59007_1931_1_41 (ec59007_1931_1_1522 p) (ec59007_1931_1_2298 p)

private theorem ec59007_1931_1_2315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_522 (ec59007_1931_1_1522 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_522 ec59007_1931_1_41 (ec59007_1931_1_1522 p) (ec59007_1931_1_2298 p)

private theorem ec59007_1931_1_2316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) ec59007_1931_1_49 ec59007_1931_1_999 → @Eq Real ec59007_1931_1_49 ec59007_1931_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1206 ec59007_1931_1_999) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1627 p ec59007_1931_1_222 ec59007_1931_1_49 ec59007_1931_1_1206 ec59007_1931_1_999 (ec59007_1931_1_2307 p)

private theorem ec59007_1931_1_2317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_744 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1223 ec59007_1931_1_744) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1223 ec59007_1931_1_744 Bool.false Bool.true (ec59007_1931_1_2310 p)

private theorem ec59007_1931_1_2318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1267 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1216 ec59007_1931_1_1267) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1216 ec59007_1931_1_1267 Bool.false Bool.false (ec59007_1931_1_2308 p)

private theorem ec59007_1931_1_2321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1931_1_52) ec59007_1931_1_938 → @Eq Real ec59007_1931_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1931_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1002 ec59007_1931_1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p ec59007_1931_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1931_1_52) ec59007_1931_1_1002 ec59007_1931_1_938 (ec59007_1931_1_2314 p)

private theorem ec59007_1931_1_2322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_393 p) (ec59007_1931_1_170 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1109 ec59007_1931_1_1093) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1963 p (ec59007_1931_1_2010 p)

private theorem ec59007_1931_1_2323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1109 ec59007_1931_1_1093) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2322 p (ec59007_1931_1_1097 p)

private theorem ec59007_1931_1_2324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_507 (ec59007_1931_1_1517 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_507 ec59007_1931_1_42 (ec59007_1931_1_1517 p) (ec59007_1931_1_2315 p)

private theorem ec59007_1931_1_2325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_507 ec59007_1931_1_42 (ec59007_1931_1_1517 p) (ec59007_1931_1_2315 p)

private theorem ec59007_1931_1_2326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_507 ec59007_1931_1_42 (ec59007_1931_1_1517 p) (ec59007_1931_1_2315 p)

private theorem ec59007_1931_1_2336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1358) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1358 Bool.false (nat_lit 3276799) (ec59007_1931_1_2323 p)

private theorem ec59007_1931_1_2337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_42) (Nat.mul (nat_lit 1) ec59007_1931_1_995) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p ec59007_1931_1_42 ec59007_1931_1_995 (nat_lit 1) (ec59007_1931_1_2325 p)

private theorem ec59007_1931_1_2338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_42)) (Nat.mul (nat_lit 256) ec59007_1931_1_994) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p ec59007_1931_1_42 ec59007_1931_1_994 (nat_lit 256) (ec59007_1931_1_2326 p)

private theorem ec59007_1931_1_2339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_923 ec59007_1931_1_864) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1965 p (ec59007_1931_1_2028 p)

private theorem ec59007_1931_1_2340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_503 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_497 (ec59007_1931_1_503 p) (ec59007_1931_1_1509 p) (ec59007_1931_1_2324 p)

private theorem ec59007_1931_1_2341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_497 (ec59007_1931_1_1509 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_497 (ec59007_1931_1_503 p) (ec59007_1931_1_1509 p) (ec59007_1931_1_2324 p)

private theorem ec59007_1931_1_2342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_497 (ec59007_1931_1_503 p) (ec59007_1931_1_1509 p) (ec59007_1931_1_2324 p)

private theorem ec59007_1931_1_2347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_923 ec59007_1931_1_864) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2339 p (ec59007_1931_1_1583 p)

private theorem ec59007_1931_1_2350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec59007_1931_1_391) ec59007_1931_1_871 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec59007_1931_1_391) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1003 ec59007_1931_1_871) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec59007_1931_1_391) ec59007_1931_1_1003 ec59007_1931_1_871 (ec59007_1931_1_2338 p)

private theorem ec59007_1931_1_2351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_41 ec59007_1931_1_1007 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_100 ec59007_1931_1_41) (Nat.add ec59007_1931_1_1006 ec59007_1931_1_1007) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p ec59007_1931_1_100 ec59007_1931_1_41 ec59007_1931_1_1006 ec59007_1931_1_1007 (ec59007_1931_1_2337 p)

private theorem ec59007_1931_1_2355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_503 p))) ec59007_1931_1_986 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1931_1_1666 p) (ec59007_1931_1_503 p) ec59007_1931_1_986 (ec59007_1931_1_2340 p)

private theorem ec59007_1931_1_2356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1364 ec59007_1931_1_1493) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1364 ec59007_1931_1_1493 Bool.false Bool.true (ec59007_1931_1_2336 p)

private theorem ec59007_1931_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_302 p) ec59007_1931_1_1265 → @Eq Real (ec59007_1931_1_503 p) (ec59007_1931_1_302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_990 ec59007_1931_1_1265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_503 p) (ec59007_1931_1_302 p) ec59007_1931_1_990 ec59007_1931_1_1265 (ec59007_1931_1_2342 p)

private theorem ec59007_1931_1_2358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1193 Bool.false (nat_lit 65535) (ec59007_1931_1_2347 p)

private theorem ec59007_1931_1_2359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_487) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_487 ec59007_1931_1_55 (ec59007_1931_1_1500 p) (ec59007_1931_1_2341 p)

private theorem ec59007_1931_1_2360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_487 (ec59007_1931_1_1500 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_487 ec59007_1931_1_55 (ec59007_1931_1_1500 p) (ec59007_1931_1_2341 p)

private theorem ec59007_1931_1_2362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_395 p) (ec59007_1931_1_110 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_895 ec59007_1931_1_897) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1998 p (ec59007_1931_1_2014 p)

private theorem ec59007_1931_1_2363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_895 ec59007_1931_1_897) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2362 p (ec59007_1931_1_316 p)

private theorem ec59007_1931_1_2366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_524 p) ec59007_1931_1_976 → @Eq Real (ec59007_1931_1_524 p) (ec59007_1931_1_506 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_986 ec59007_1931_1_976) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1678 p (ec59007_1931_1_506 p) (ec59007_1931_1_524 p) ec59007_1931_1_986 ec59007_1931_1_976 (ec59007_1931_1_2355 p)

private theorem ec59007_1931_1_2367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_100 ec59007_1931_1_41) ec59007_1931_1_1292 → @Eq Real ec59007_1931_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_100 ec59007_1931_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_982 ec59007_1931_1_1292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p ec59007_1931_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_100 ec59007_1931_1_41) ec59007_1931_1_982 ec59007_1931_1_1292 (ec59007_1931_1_2359 p)

private theorem ec59007_1931_1_2369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_524 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_470) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_470 (ec59007_1931_1_524 p) (ec59007_1931_1_1485 p) (ec59007_1931_1_2360 p)

private theorem ec59007_1931_1_2370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_470 (ec59007_1931_1_1485 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_470 (ec59007_1931_1_524 p) (ec59007_1931_1_1485 p) (ec59007_1931_1_2360 p)

private theorem ec59007_1931_1_2371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1195 Bool.false (nat_lit 65535) (ec59007_1931_1_2363 p)

private theorem ec59007_1931_1_2372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_432 p) (ec59007_1931_1_132 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1020 ec59007_1931_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2294 p (ec59007_1931_1_1786 p)

private theorem ec59007_1931_1_2373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1020 ec59007_1931_1_1147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2372 p (ec59007_1931_1_635 p)

private theorem ec59007_1931_1_2375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1235 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1201 ec59007_1931_1_1235) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1201 ec59007_1931_1_1235 Bool.false Bool.false (ec59007_1931_1_2371 p)

private theorem ec59007_1931_1_2377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_450 ec59007_1931_1_56 (ec59007_1931_1_1477 p) (ec59007_1931_1_2370 p)

private theorem ec59007_1931_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_450 (ec59007_1931_1_1477 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_450 ec59007_1931_1_56 (ec59007_1931_1_1477 p) (ec59007_1931_1_2370 p)

private theorem ec59007_1931_1_2381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 182533962596332339199)) ec59007_1931_1_1341) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1341 Bool.false (nat_lit 182533962596332339199) (ec59007_1931_1_2373 p)

private theorem ec59007_1931_1_2382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_1106 p) (ec59007_1931_1_1095 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1114 ec59007_1931_1_1377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1947 p (ec59007_1931_1_2111 p)

private theorem ec59007_1931_1_2383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_45 p) (ec59007_1931_1_394 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_858 ec59007_1931_1_884) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2047 p (ec59007_1931_1_2004 p)

private theorem ec59007_1931_1_2384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_858 ec59007_1931_1_884) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2383 p (ec59007_1931_1_458 p)

private theorem ec59007_1931_1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_987 ec59007_1931_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1867 p (ec59007_1931_1_2240 p)

private theorem ec59007_1931_1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_439 (ec59007_1931_1_1465 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_439 (ec59007_1931_1_383 p) (ec59007_1931_1_1465 p) (ec59007_1931_1_2378 p)

private theorem ec59007_1931_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_383 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_439 (ec59007_1931_1_383 p) (ec59007_1931_1_1465 p) (ec59007_1931_1_2378 p)

private theorem ec59007_1931_1_2390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_383 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_439 (ec59007_1931_1_383 p) (ec59007_1931_1_1465 p) (ec59007_1931_1_2378 p)

private theorem ec59007_1931_1_2393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 5570559)) ec59007_1931_1_1183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1183 Bool.false (nat_lit 5570559) (ec59007_1931_1_2384 p)

private theorem ec59007_1931_1_2395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1507 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1347 ec59007_1931_1_1507) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1347 ec59007_1931_1_1507 Bool.false Bool.true (ec59007_1931_1_2381 p)

private theorem ec59007_1931_1_2396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_56 ec59007_1931_1_964 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_383 p) ec59007_1931_1_56) (Nat.add ec59007_1931_1_954 ec59007_1931_1_964) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_383 p) ec59007_1931_1_56 ec59007_1931_1_954 ec59007_1931_1_964 (ec59007_1931_1_2390 p)

private theorem ec59007_1931_1_2398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_399 p) ec59007_1931_1_1098 → @LE.le Real Real.instLE (ec59007_1931_1_383 p) (ec59007_1931_1_399 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_955 ec59007_1931_1_1098) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_383 p) (ec59007_1931_1_399 p) ec59007_1931_1_955 ec59007_1931_1_1098 (ec59007_1931_1_2389 p)

private theorem ec59007_1931_1_2399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_410 (ec59007_1931_1_1446 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_410 (ec59007_1931_1_585 p) (ec59007_1931_1_1446 p) (ec59007_1931_1_2388 p)

private theorem ec59007_1931_1_2402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_394 p) (ec59007_1931_1_94 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_886 ec59007_1931_1_850) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2034 p (ec59007_1931_1_2037 p)

private theorem ec59007_1931_1_2403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_886 ec59007_1931_1_850) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2402 p (ec59007_1931_1_315 p)

private theorem ec59007_1931_1_2404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_936 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_959 ec59007_1931_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1914 p (ec59007_1931_1_2206 p)

private theorem ec59007_1931_1_2405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 5570559)) ec59007_1931_1_1181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1181 Bool.false (nat_lit 5570559) (ec59007_1931_1_2403 p)

private theorem ec59007_1931_1_2406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_827 ec59007_1931_1_872) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2072 p (ec59007_1931_1_2016 p)

private theorem ec59007_1931_1_2407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_827 ec59007_1931_1_872) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2406 p (ec59007_1931_1_611 p)

private theorem ec59007_1931_1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_398 (ec59007_1931_1_1426 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_398 (ec59007_1931_1_423 p) (ec59007_1931_1_1426 p) (ec59007_1931_1_2399 p)

private theorem ec59007_1931_1_2413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 5570559999)) ec59007_1931_1_1171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1171 Bool.false (nat_lit 5570559999) (ec59007_1931_1_2407 p)

private theorem ec59007_1931_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_116 p) (ec59007_1931_1_754 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_762 ec59007_1931_1_914) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2153 p (ec59007_1931_1_1968 p)

private theorem ec59007_1931_1_2417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_762 ec59007_1931_1_914) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2415 p (ec59007_1931_1_811 p)

private theorem ec59007_1931_1_2418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_692 p) (ec59007_1931_1_124 p)) (Nat.add ec59007_1931_1_1087 ec59007_1931_1_1089) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2070 p (ec59007_1931_1_2033 p)

private theorem ec59007_1931_1_2419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_374 ec59007_1931_1_52 (ec59007_1931_1_1410 p) (ec59007_1931_1_2410 p)

private theorem ec59007_1931_1_2421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_374 (ec59007_1931_1_1410 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_374 ec59007_1931_1_52 (ec59007_1931_1_1410 p) (ec59007_1931_1_2410 p)

private theorem ec59007_1931_1_2423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1338 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1177 ec59007_1931_1_1338) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1177 ec59007_1931_1_1338 Bool.false Bool.true (ec59007_1931_1_2413 p)

private theorem ec59007_1931_1_2424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1166 Bool.false (nat_lit 65535) (ec59007_1931_1_2417 p)

private theorem ec59007_1931_1_2427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_49 ec59007_1931_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1206 ec59007_1931_1_999) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2316 p (ec59007_1931_1_1846 p)

private theorem ec59007_1931_1_2428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1206 ec59007_1931_1_999) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2427 p ec59007_1931_1_272

private theorem ec59007_1931_1_2430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1931_1_52) (Nat.mul (nat_lit 2) ec59007_1931_1_924) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1671 p ec59007_1931_1_52 ec59007_1931_1_924 (nat_lit 2) (ec59007_1931_1_2419 p)

private theorem ec59007_1931_1_2431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_363 ec59007_1931_1_48 (ec59007_1931_1_1392 p) (ec59007_1931_1_2421 p)

private theorem ec59007_1931_1_2432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_363 (ec59007_1931_1_1392 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_363 ec59007_1931_1_48 (ec59007_1931_1_1392 p) (ec59007_1931_1_2421 p)

private theorem ec59007_1931_1_2434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_445 p) (ec59007_1931_1_403 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_835 ec59007_1931_1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2061 p (ec59007_1931_1_2064 p)

private theorem ec59007_1931_1_2435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_835 ec59007_1931_1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2434 p (ec59007_1931_1_419 p)

private theorem ec59007_1931_1_2437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1170 ec59007_1931_1_1161) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1170 ec59007_1931_1_1161 Bool.false Bool.false (ec59007_1931_1_2424 p)

private theorem ec59007_1931_1_2440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1931_1_1384) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1384 Bool.false (nat_lit 196607) (ec59007_1931_1_2428 p)

private theorem ec59007_1931_1_2441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 5570559999)) ec59007_1931_1_1163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1163 Bool.false (nat_lit 5570559999) (ec59007_1931_1_2435 p)

private theorem ec59007_1931_1_2445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_936 p) (ec59007_1931_1_911 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_966 ec59007_1931_1_1200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1916 p (ec59007_1931_1_2270 p)

private theorem ec59007_1931_1_2447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_966 ec59007_1931_1_1200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2445 p (ec59007_1931_1_909 p)

private theorem ec59007_1931_1_2448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_333 (ec59007_1931_1_1363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_333 (ec59007_1931_1_116 p) (ec59007_1931_1_1363 p) (ec59007_1931_1_2432 p)

private theorem ec59007_1931_1_2450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_116 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_333) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_333 (ec59007_1931_1_116 p) (ec59007_1931_1_1363 p) (ec59007_1931_1_2432 p)

private theorem ec59007_1931_1_2452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_116 p) (ec59007_1931_1_45 p)) (Nat.add ec59007_1931_1_757 ec59007_1931_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2151 p (ec59007_1931_1_2004 p)

private theorem ec59007_1931_1_2455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_124 p) (ec59007_1931_1_395 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1088 ec59007_1931_1_1081) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2046 p (ec59007_1931_1_2100 p)

private theorem ec59007_1931_1_2456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1169 ec59007_1931_1_1186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1169 ec59007_1931_1_1186 Bool.false Bool.false (ec59007_1931_1_2441 p)

private theorem ec59007_1931_1_2457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1088 ec59007_1931_1_1081) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2455 p (ec59007_1931_1_1165 p)

private theorem ec59007_1931_1_2459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 1)) ec59007_1931_1_1372) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1372 Bool.false (nat_lit 1) (ec59007_1931_1_2447 p)

private theorem ec59007_1931_1_2463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_45 p) ec59007_1931_1_1077 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_116 p) (ec59007_1931_1_45 p)) (Nat.add ec59007_1931_1_908 ec59007_1931_1_1077) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_116 p) (ec59007_1931_1_45 p) ec59007_1931_1_908 ec59007_1931_1_1077 (ec59007_1931_1_2450 p)

private theorem ec59007_1931_1_2465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_286) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_286 (ec59007_1931_1_599 p) (ec59007_1931_1_1290 p) (ec59007_1931_1_2448 p)

private theorem ec59007_1931_1_2466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_286 (ec59007_1931_1_1290 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_286 (ec59007_1931_1_599 p) (ec59007_1931_1_1290 p) (ec59007_1931_1_2448 p)

private theorem ec59007_1931_1_2469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1375 ec59007_1931_1_1280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1375 ec59007_1931_1_1280 Bool.false Bool.false (ec59007_1931_1_2459 p)

private theorem ec59007_1931_1_2470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1333 Bool.false (nat_lit 3276799) (ec59007_1931_1_2457 p)

private theorem ec59007_1931_1_2472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_263 (ec59007_1931_1_1176 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_263 (ec59007_1931_1_567 p) (ec59007_1931_1_1176 p) (ec59007_1931_1_2466 p)

private theorem ec59007_1931_1_2473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_263 (ec59007_1931_1_567 p) (ec59007_1931_1_1176 p) (ec59007_1931_1_2466 p)

private theorem ec59007_1931_1_2474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_567 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_263) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_263 (ec59007_1931_1_567 p) (ec59007_1931_1_1176 p) (ec59007_1931_1_2466 p)

private theorem ec59007_1931_1_2477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_432 p) (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_812 ec59007_1931_1_794) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2087 p (ec59007_1931_1_2085 p)

private theorem ec59007_1931_1_2479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_812 ec59007_1931_1_794) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2477 p (ec59007_1931_1_420 p)

private theorem ec59007_1931_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1367 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1335 ec59007_1931_1_1367) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1335 ec59007_1931_1_1367 Bool.false Bool.true (ec59007_1931_1_2470 p)

private theorem ec59007_1931_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 3650722201599606783)) ec59007_1931_1_1160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1160 Bool.false (nat_lit 3650722201599606783) (ec59007_1931_1_2479 p)

private theorem ec59007_1931_1_2485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1061 ec59007_1931_1_1162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1695 p (ec59007_1931_1_2452 p)

private theorem ec59007_1931_1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_199 (ec59007_1931_1_774 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_199 (ec59007_1931_1_883 p) (ec59007_1931_1_774 p) (ec59007_1931_1_2472 p)

private theorem ec59007_1931_1_2487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_199 (ec59007_1931_1_883 p) (ec59007_1931_1_774 p) (ec59007_1931_1_2472 p)

private theorem ec59007_1931_1_2488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1931_1_883 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 ec59007_1931_1_199) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p ec59007_1931_1_199 (ec59007_1931_1_883 p) (ec59007_1931_1_774 p) (ec59007_1931_1_2472 p)

private theorem ec59007_1931_1_2489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_599 p) ec59007_1931_1_896 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_567 p) (ec59007_1931_1_599 p)) (Nat.add ec59007_1931_1_889 ec59007_1931_1_896) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_567 p) (ec59007_1931_1_599 p) ec59007_1931_1_889 ec59007_1931_1_896 (ec59007_1931_1_2473 p)

private theorem ec59007_1931_1_2490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_383 p) ec59007_1931_1_56) ec59007_1931_1_1260 → @Eq Real (ec59007_1931_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_383 p) ec59007_1931_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_888 ec59007_1931_1_1260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1677 p (ec59007_1931_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_383 p) ec59007_1931_1_56) ec59007_1931_1_888 ec59007_1931_1_1260 (ec59007_1931_1_2474 p)

private theorem ec59007_1931_1_2497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_125 (ec59007_1931_1_608 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_125 ec59007_1931_1_391 (ec59007_1931_1_608 p) (ec59007_1931_1_2486 p)

private theorem ec59007_1931_1_2498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_125 ec59007_1931_1_391 (ec59007_1931_1_608 p) (ec59007_1931_1_2486 p)

private theorem ec59007_1931_1_2499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) ec59007_1931_1_413 ec59007_1931_1_870 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_883 p) ec59007_1931_1_413) (Nat.add ec59007_1931_1_876 ec59007_1931_1_870) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1672 p (ec59007_1931_1_883 p) ec59007_1931_1_413 ec59007_1931_1_876 ec59007_1931_1_870 (ec59007_1931_1_2487 p)

private theorem ec59007_1931_1_2500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_567 p) (ec59007_1931_1_599 p)) ec59007_1931_1_1190 → @LE.le Real Real.instLE (ec59007_1931_1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_567 p) (ec59007_1931_1_599 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_868 ec59007_1931_1_1190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1673 p (ec59007_1931_1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_567 p) (ec59007_1931_1_599 p)) ec59007_1931_1_868 ec59007_1931_1_1190 (ec59007_1931_1_2488 p)

private theorem ec59007_1931_1_2504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_919 ec59007_1931_1_1232) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1976 p (ec59007_1931_1_2271 p)

private theorem ec59007_1931_1_2507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (ec59007_1931_1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_70 (ec59007_1931_1_452 p) ec59007_1931_1_389 (ec59007_1931_1_2497 p)

private theorem ec59007_1931_1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_70 ec59007_1931_1_389 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_70 (ec59007_1931_1_452 p) ec59007_1931_1_389 (ec59007_1931_1_2497 p)

private theorem ec59007_1931_1_2509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec59007_1931_1_391) (Nat.mul (nat_lit 406) ec59007_1931_1_861) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1682 p (nat_lit 406) (ec59007_1931_1_2498 p)

private theorem ec59007_1931_1_2511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_1931_1_391) (Nat.mul (nat_lit 1) ec59007_1931_1_861) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1682 p (nat_lit 1) (ec59007_1931_1_2498 p)

private theorem ec59007_1931_1_2513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p) ec59007_1931_1_11 ec59007_1931_1_249 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1665 p ec59007_1931_1_11 ec59007_1931_1_46 ec59007_1931_1_249 (ec59007_1931_1_2508 p)

private theorem ec59007_1931_1_2515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 ec59007_1931_1_11) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p ec59007_1931_1_11 ec59007_1931_1_46 ec59007_1931_1_249 (ec59007_1931_1_2508 p)

private theorem ec59007_1931_1_2518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_692 p) (ec59007_1931_1_634 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1086 ec59007_1931_1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2071 p (ec59007_1931_1_2171 p)

private theorem ec59007_1931_1_2521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1086 ec59007_1931_1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2518 p (ec59007_1931_1_1583 p)

private theorem ec59007_1931_1_2523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1931_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1931_1_814 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1668 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13468629171098458153212866553412075632640)) (ec59007_1931_1_2513 p)

private theorem ec59007_1931_1_2524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13468629171098458153212866553412075632640) ec59007_1931_1_814 (ec59007_1931_1_1663 p)) ec59007_1931_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1931_1_814 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1669 p (nat_lit 1) ec59007_1931_1_99 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13468629171098458153212866553412075632640)) (ec59007_1931_1_2513 p)

private theorem ec59007_1931_1_2525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_838 ec59007_1931_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2060 p (ec59007_1931_1_2206 p)

private theorem ec59007_1931_1_2528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1624 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_106 ec59007_1931_1_52) (Nat.add ec59007_1931_1_780 ec59007_1931_1_777) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2146 p (ec59007_1931_1_2108 p)

private theorem ec59007_1931_1_2531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1325 Bool.false (nat_lit 3276799) (ec59007_1931_1_2521 p)

private theorem ec59007_1931_1_2534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_452 p) (ec59007_1931_1_446 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_742 ec59007_1931_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2177 p (ec59007_1931_1_2094 p)

private theorem ec59007_1931_1_2535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_742 ec59007_1931_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2534 p (ec59007_1931_1_429 p)

private theorem ec59007_1931_1_2536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1931_1_99) (Nat.mul (nat_lit 1048576) ec59007_1931_1_829) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1680 p (nat_lit 1048576) (ec59007_1931_1_2524 p)

private theorem ec59007_1931_1_2537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_1931_1_99)) (Nat.mul (nat_lit 18446744073709551616) ec59007_1931_1_832) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1676 p ec59007_1931_1_99 ec59007_1931_1_832 (nat_lit 18446744073709551616) (ec59007_1931_1_2523 p)

private theorem ec59007_1931_1_2540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_727 ec59007_1931_1_813) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2227 p (ec59007_1931_1_2073 p)

private theorem ec59007_1931_1_2542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_48 ec59007_1931_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_751 ec59007_1931_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2165 p (ec59007_1931_1_2120 p)

private theorem ec59007_1931_1_2543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_751 ec59007_1931_1_766) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2542 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_1931_1_2544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1113) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1113 Bool.false (nat_lit 65535) (ec59007_1931_1_2535 p)

private theorem ec59007_1931_1_2545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_866 ec59007_1931_1_1205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2040 p (ec59007_1931_1_2268 p)

private theorem ec59007_1931_1_2548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (ec59007_1931_1_401 p) ec59007_1931_1_1035 → @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_842 ec59007_1931_1_1035) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1675 p ec59007_1931_1_165 (ec59007_1931_1_401 p) ec59007_1931_1_842 ec59007_1931_1_1035 (ec59007_1931_1_2537 p)

private theorem ec59007_1931_1_2551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_866 ec59007_1931_1_1205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2545 p (ec59007_1931_1_1591 p)

private theorem ec59007_1931_1_2552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_1931_1_416 ec59007_1931_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_758 ec59007_1931_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2178 p (ec59007_1931_1_2117 p)

private theorem ec59007_1931_1_2553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_758 ec59007_1931_1_785) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2552 p ec59007_1931_1_279

private theorem ec59007_1931_1_2554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 1900543)) ec59007_1931_1_1110) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1110 Bool.false (nat_lit 1900543) (ec59007_1931_1_2543 p)

private theorem ec59007_1931_1_2556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1122 ec59007_1931_1_1380) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1122 ec59007_1931_1_1380 Bool.false Bool.false (ec59007_1931_1_2544 p)

private theorem ec59007_1931_1_2557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_343 p) ec59007_1931_1_46) (Nat.add ec59007_1931_1_1158 ec59007_1931_1_843) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1734 p (ec59007_1931_1_2515 p)

private theorem ec59007_1931_1_2560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1350) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1350 Bool.false (nat_lit 65535) (ec59007_1931_1_2551 p)

private theorem ec59007_1931_1_2561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 7423)) ec59007_1931_1_1123) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1123 Bool.false (nat_lit 7423) (ec59007_1931_1_2553 p)

private theorem ec59007_1931_1_2562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1133 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1115 ec59007_1931_1_1133) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1115 ec59007_1931_1_1133 Bool.false Bool.false (ec59007_1931_1_2554 p)

private theorem ec59007_1931_1_2563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_426 p) (ec59007_1931_1_452 p)) (Nat.add ec59007_1931_1_1156 ec59007_1931_1_853) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1770 p (ec59007_1931_1_2507 p)

private theorem ec59007_1931_1_2564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_951 p) (ec59007_1931_1_978 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_988 ec59007_1931_1_1172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1895 p (ec59007_1931_1_2404 p)

private theorem ec59007_1931_1_2571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_156 ec59007_1931_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_722 ec59007_1931_1_759) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2226 p (ec59007_1931_1_2163 p)

private theorem ec59007_1931_1_2572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_722 ec59007_1931_1_759) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2571 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec59007_1931_1_2580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 63103)) ec59007_1931_1_1094) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1094 Bool.true (nat_lit 63103) (ec59007_1931_1_2572 p)

private theorem ec59007_1931_1_2586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1100 ec59007_1931_1_1187) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1100 ec59007_1931_1_1187 Bool.true Bool.false (ec59007_1931_1_2580 p)

private theorem ec59007_1931_1_2590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_445 p) (ec59007_1931_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1045 ec59007_1931_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2269 p (ec59007_1931_1_2140 p)

private theorem ec59007_1931_1_2592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1045 ec59007_1931_1_1074) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2590 p (ec59007_1931_1_611 p)

private theorem ec59007_1931_1_2593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1036 ec59007_1931_1_1131) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1823 p (ec59007_1931_1_2525 p)

private theorem ec59007_1931_1_2594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1036 ec59007_1931_1_1131) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2593 p (ec59007_1931_1_527 p)

private theorem ec59007_1931_1_2599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 5570559999)) ec59007_1931_1_1334) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1334 Bool.true (nat_lit 5570559999) (ec59007_1931_1_2594 p)

private theorem ec59007_1931_1_2600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 278524723199)) ec59007_1931_1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1316 Bool.false (nat_lit 278524723199) (ec59007_1931_1_2592 p)

private theorem ec59007_1931_1_2602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_727 ec59007_1931_1_813) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2540 p (ec59007_1931_1_1824 p)

private theorem ec59007_1931_1_2603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_383 p) (ec59007_1931_1_399 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_955 ec59007_1931_1_1098) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2398 p (ec59007_1931_1_1990 p)

private theorem ec59007_1931_1_2604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1431 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1317 ec59007_1931_1_1431) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1317 ec59007_1931_1_1431 Bool.false Bool.true (ec59007_1931_1_2600 p)

private theorem ec59007_1931_1_2605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 3650722201599606783)) ec59007_1931_1_1120) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1120 Bool.true (nat_lit 3650722201599606783) (ec59007_1931_1_2602 p)

private theorem ec59007_1931_1_2609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1216 ec59007_1931_1_1267) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2318 p (ec59007_1931_1_2135 p)

private theorem ec59007_1931_1_2615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1513 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1453 ec59007_1931_1_1513) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1453 ec59007_1931_1_1513 Bool.false Bool.true (ec59007_1931_1_2609 p)

private theorem ec59007_1931_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1223 ec59007_1931_1_744) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2317 p (ec59007_1931_1_2241 p)

private theorem ec59007_1931_1_2628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_549 p) (ec59007_1931_1_392 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1125 ec59007_1931_1_1306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1898 p (ec59007_1931_1_2557 p)

private theorem ec59007_1931_1_2629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1407 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1329 ec59007_1931_1_1407) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1329 ec59007_1931_1_1407 Bool.true Bool.true (ec59007_1931_1_2625 p)

private theorem ec59007_1931_1_2633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_754 p) (ec59007_1931_1_728 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1084 ec59007_1931_1_1337) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2093 p (ec59007_1931_1_2418 p)

private theorem ec59007_1931_1_2640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_116 p) (ec59007_1931_1_45 p)) (Nat.add ec59007_1931_1_908 ec59007_1931_1_1077) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2463 p (ec59007_1931_1_2121 p)

private theorem ec59007_1931_1_2641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1230 ec59007_1931_1_1203) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2293 p (ec59007_1931_1_2358 p)

private theorem ec59007_1931_1_2643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1443 ec59007_1931_1_1481) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1443 ec59007_1931_1_1481 Bool.false Bool.false (ec59007_1931_1_2641 p)

private theorem ec59007_1931_1_2644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_100 ec59007_1931_1_41) (Nat.add ec59007_1931_1_1006 ec59007_1931_1_1007) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2351 p (ec59007_1931_1_2313 p)

private theorem ec59007_1931_1_2646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1261 ec59007_1931_1_1387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2191 p (ec59007_1931_1_2440 p)

private theorem ec59007_1931_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1201 ec59007_1931_1_1235) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2375 p (ec59007_1931_1_2304 p)

private theorem ec59007_1931_1_2648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1474 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1445 ec59007_1931_1_1474) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1445 ec59007_1931_1_1474 Bool.false Bool.false (ec59007_1931_1_2647 p)

private theorem ec59007_1931_1_2649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_343 p) (ec59007_1931_1_271 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1159 ec59007_1931_1_1287) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1736 p (ec59007_1931_1_2640 p)

private theorem ec59007_1931_1_2650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_524 p) (ec59007_1931_1_506 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_986 ec59007_1931_1_976) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2366 p (ec59007_1931_1_2369 p)

private theorem ec59007_1931_1_2651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_986 ec59007_1931_1_976) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2650 p (ec59007_1931_1_504 p)

private theorem ec59007_1931_1_2652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1275 Bool.false (nat_lit 3276799) (ec59007_1931_1_2651 p)

private theorem ec59007_1931_1_2654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_162 p) ec59007_1931_1_48) (Nat.add ec59007_1931_1_1014 ec59007_1931_1_916) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2311 p (ec59007_1931_1_2431 p)

private theorem ec59007_1931_1_2655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1282 ec59007_1931_1_1422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1282 ec59007_1931_1_1422 Bool.false Bool.false (ec59007_1931_1_2652 p)

private theorem ec59007_1931_1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_46 ec59007_1931_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_719 ec59007_1931_1_1130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2190 p (ec59007_1931_1_2528 p)

private theorem ec59007_1931_1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_719 ec59007_1931_1_1130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2656 p ec59007_1931_1_268

private theorem ec59007_1931_1_2658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec59007_1931_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1002 ec59007_1931_1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2321 p (ec59007_1931_1_2430 p)

private theorem ec59007_1931_1_2659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1002 ec59007_1931_1_938) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2658 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec59007_1931_1_2660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1931_1_1277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1635 p ec59007_1931_1_1277 Bool.false (nat_lit 65535) (ec59007_1931_1_2657 p)

private theorem ec59007_1931_1_2661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1268) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1268 Bool.false (nat_lit 3276799) (ec59007_1931_1_2659 p)

private theorem ec59007_1931_1_2663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_383 p) ec59007_1931_1_56) (Nat.add ec59007_1931_1_954 ec59007_1931_1_964) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2396 p (ec59007_1931_1_2377 p)

private theorem ec59007_1931_1_2666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1328 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1273 ec59007_1931_1_1328) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1273 ec59007_1931_1_1328 Bool.false Bool.false (ec59007_1931_1_2661 p)

private theorem ec59007_1931_1_2668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_403 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_1052 ec59007_1931_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2252 p (ec59007_1931_1_2536 p)

private theorem ec59007_1931_1_2669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_634 p) (ec59007_1931_1_598 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1071 ec59007_1931_1_1303) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2198 p (ec59007_1931_1_2563 p)

private theorem ec59007_1931_1_2672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1071 ec59007_1931_1_1303) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2669 p (ec59007_1931_1_1591 p)

private theorem ec59007_1931_1_2674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1437) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1437 Bool.false (nat_lit 3276799) (ec59007_1931_1_2672 p)

private theorem ec59007_1931_1_2675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_401 p) ec59007_1931_1_150) (Nat.add ec59007_1931_1_1035 ec59007_1931_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2283 p (ec59007_1931_1_2536 p)

private theorem ec59007_1931_1_2676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1931_1_165 (ec59007_1931_1_401 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_842 ec59007_1931_1_1035) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2548 p (ec59007_1931_1_2275 p)

private theorem ec59007_1931_1_2677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1526 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1438 ec59007_1931_1_1526) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1438 ec59007_1931_1_1526 Bool.false Bool.false (ec59007_1931_1_2674 p)

private theorem ec59007_1931_1_2678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1931_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec59007_1931_1_391) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1003 ec59007_1931_1_871) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2350 p (ec59007_1931_1_2509 p)

private theorem ec59007_1931_1_2679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1003 ec59007_1931_1_871) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2678 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec59007_1931_1_2683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 12799)) ec59007_1931_1_1244) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1244 Bool.false (nat_lit 12799) (ec59007_1931_1_2679 p)

private theorem ec59007_1931_1_2685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1169 ec59007_1931_1_1186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2456 p (ec59007_1931_1_2405 p)

private theorem ec59007_1931_1_2689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1472 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1250 ec59007_1931_1_1472) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1250 ec59007_1931_1_1472 Bool.false Bool.false (ec59007_1931_1_2683 p)

private theorem ec59007_1931_1_2694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1931_1_448 p) (ec59007_1931_1_483 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1148 ec59007_1931_1_1253) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1843 p (ec59007_1931_1_2668 p)

private theorem ec59007_1931_1_2695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1148 ec59007_1931_1_1253) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2694 p (ec59007_1931_1_527 p)

private theorem ec59007_1931_1_2696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_842 ec59007_1931_1_1035) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2676 p (ec59007_1931_1_1824 p)

private theorem ec59007_1931_1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1170 ec59007_1931_1_1161) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2437 p (ec59007_1931_1_2481 p)

private theorem ec59007_1931_1_2698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 278524723199)) ec59007_1931_1_1433) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1433 Bool.true (nat_lit 278524723199) (ec59007_1931_1_2695 p)

private theorem ec59007_1931_1_2699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 182533962596332339196)) ec59007_1931_1_1241) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1241 Bool.true (nat_lit 182533962596332339196) (ec59007_1931_1_2696 p)

private theorem ec59007_1931_1_2702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1418 ec59007_1931_1_1427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1418 ec59007_1931_1_1427 Bool.false Bool.false (ec59007_1931_1_2697 p)

private theorem ec59007_1931_1_2703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1525 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1435 ec59007_1931_1_1525) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1435 ec59007_1931_1_1525 Bool.true Bool.false (ec59007_1931_1_2698 p)

private theorem ec59007_1931_1_2705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1249 ec59007_1931_1_1349) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1249 ec59007_1931_1_1349 Bool.true Bool.false (ec59007_1931_1_2699 p)

private theorem ec59007_1931_1_2708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_567 p) (ec59007_1931_1_599 p)) (Nat.add ec59007_1931_1_889 ec59007_1931_1_896) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2489 p (ec59007_1931_1_2465 p)

private theorem ec59007_1931_1_2715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1931_1_422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_401 p) ec59007_1931_1_150) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1136 ec59007_1931_1_1242) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1887 p (ec59007_1931_1_2675 p)

private theorem ec59007_1931_1_2716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1136 ec59007_1931_1_1242) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2715 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1931_1_401 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1931_1_73 p) ec59007_1931_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec59007_1931_1_2717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 2)) ec59007_1931_1_1428) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1428 Bool.true (nat_lit 2) (ec59007_1931_1_2716 p)

private theorem ec59007_1931_1_2718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1931_1_1666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_883 p) ec59007_1931_1_413) (Nat.add ec59007_1931_1_876 ec59007_1931_1_870) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2499 p (ec59007_1931_1_2511 p)

private theorem ec59007_1931_1_2719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1100 ec59007_1931_1_1187) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2586 p (ec59007_1931_1_2393 p)

private theorem ec59007_1931_1_2720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1445 ec59007_1931_1_1474) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2648 p (ec59007_1931_1_2101 p)

private theorem ec59007_1931_1_2722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1538 ec59007_1931_1_1551) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1538 ec59007_1931_1_1551 Bool.false Bool.false (ec59007_1931_1_2720 p)

private theorem ec59007_1931_1_2726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1177 ec59007_1931_1_1338) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2423 p (ec59007_1931_1_2599 p)

private theorem ec59007_1931_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1115 ec59007_1931_1_1133) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2562 p (ec59007_1931_1_2561 p)

private theorem ec59007_1931_1_2732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1931_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1931_1_100 ec59007_1931_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_982 ec59007_1931_1_1292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2367 p (ec59007_1931_1_2644 p)

private theorem ec59007_1931_1_2733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_982 ec59007_1931_1_1292) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2732 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 75) (nat_lit 1) (nat_lit 3) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec59007_1931_1_2734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_947 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_883 p) ec59007_1931_1_413) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1119 ec59007_1931_1_1185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1926 p (ec59007_1931_1_2718 p)

private theorem ec59007_1931_1_2735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1420) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1420 Bool.false (nat_lit 3276799) (ec59007_1931_1_2733 p)

private theorem ec59007_1931_1_2739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_503 p) (ec59007_1931_1_302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_990 ec59007_1931_1_1265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2357 p (ec59007_1931_1_2654 p)

private theorem ec59007_1931_1_2740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_990 ec59007_1931_1_1265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2739 p (ec59007_1931_1_1054 p)

private theorem ec59007_1931_1_2742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1408 Bool.false (nat_lit 3276799) (ec59007_1931_1_2740 p)

private theorem ec59007_1931_1_2747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1375 ec59007_1931_1_1280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2469 p (ec59007_1931_1_2660 p)

private theorem ec59007_1931_1_2748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1483 ec59007_1931_1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1483 ec59007_1931_1_1459 Bool.false Bool.false (ec59007_1931_1_2747 p)

private theorem ec59007_1931_1_2749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1931_1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_383 p) ec59007_1931_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_888 ec59007_1931_1_1260) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2490 p (ec59007_1931_1_2663 p)

private theorem ec59007_1931_1_2751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1238 ec59007_1931_1_1460) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2251 p (ec59007_1931_1_2726 p)

private theorem ec59007_1931_1_2752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1273 ec59007_1931_1_1328) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2666 p (ec59007_1931_1_2531 p)

private theorem ec59007_1931_1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1931_1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1931_1_567 p) (ec59007_1931_1_599 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_868 ec59007_1931_1_1190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2500 p (ec59007_1931_1_2708 p)

private theorem ec59007_1931_1_2760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1443 ec59007_1931_1_1481) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2643 p (ec59007_1931_1_2646 p)

private theorem ec59007_1931_1_2762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1558 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1543 ec59007_1931_1_1558) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1543 ec59007_1931_1_1558 Bool.false Bool.true (ec59007_1931_1_2760 p)

private theorem ec59007_1931_1_2764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_868 ec59007_1931_1_1190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2758 p (ec59007_1931_1_1812 p)

private theorem ec59007_1931_1_2766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_1931_1_1342) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1670 p ec59007_1931_1_1342 Bool.false (nat_lit 3276799) (ec59007_1931_1_2764 p)

private theorem ec59007_1931_1_2770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1317 ec59007_1931_1_1431) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2604 p (ec59007_1931_1_2717 p)

private theorem ec59007_1931_1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1122 ec59007_1931_1_1380) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2556 p (ec59007_1931_1_2730 p)

private theorem ec59007_1931_1_2774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1329 ec59007_1931_1_1407) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2629 p (ec59007_1931_1_2719 p)

private theorem ec59007_1931_1_2775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1519 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1501 ec59007_1931_1_1519) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1501 ec59007_1931_1_1519 Bool.true Bool.false (ec59007_1931_1_2774 p)

private theorem ec59007_1931_1_2778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1418 ec59007_1931_1_1427) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2702 p (ec59007_1931_1_2685 p)

private theorem ec59007_1931_1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1282 ec59007_1931_1_1422) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2655 p (ec59007_1931_1_2735 p)

private theorem ec59007_1931_1_2781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1496 ec59007_1931_1_1520) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1496 ec59007_1931_1_1520 Bool.false Bool.false (ec59007_1931_1_2780 p)

private theorem ec59007_1931_1_2782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1453 ec59007_1931_1_1513) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2615 p (ec59007_1931_1_2751 p)

private theorem ec59007_1931_1_2783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1347 ec59007_1931_1_1507) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2395 p (ec59007_1931_1_2770 p)

private theorem ec59007_1931_1_2784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1563 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1541 ec59007_1931_1_1563) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1541 ec59007_1931_1_1563 Bool.true Bool.true (ec59007_1931_1_2783 p)

private theorem ec59007_1931_1_2787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1250 ec59007_1931_1_1472) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2689 p (ec59007_1931_1_2752 p)

private theorem ec59007_1931_1_2791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1249 ec59007_1931_1_1349) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2705 p (ec59007_1931_1_2766 p)

private theorem ec59007_1931_1_2796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1483 ec59007_1931_1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2748 p (ec59007_1931_1_2773 p)

private theorem ec59007_1931_1_2801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1543 ec59007_1931_1_1558) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2762 p (ec59007_1931_1_2782 p)

private theorem ec59007_1931_1_2802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1653 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1610 ec59007_1931_1_1653) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1610 ec59007_1931_1_1653 Bool.true Bool.true (ec59007_1931_1_2801 p)

private theorem ec59007_1931_1_2803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1501 ec59007_1931_1_1519) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2775 p (ec59007_1931_1_2778 p)

private theorem ec59007_1931_1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1605 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1573 ec59007_1931_1_1605) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1632 p ec59007_1931_1_1573 ec59007_1931_1_1605 Bool.true Bool.false (ec59007_1931_1_2803 p)

private theorem ec59007_1931_1_2809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1538 ec59007_1931_1_1551) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2722 p (ec59007_1931_1_2796 p)

private theorem ec59007_1931_1_2810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1496 ec59007_1931_1_1520) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2781 p (ec59007_1931_1_2787 p)

private theorem ec59007_1931_1_2813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) ec59007_1931_1_1614 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1666 p) (Nat.add ec59007_1931_1_1571 ec59007_1931_1_1614) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1674 p ec59007_1931_1_1571 ec59007_1931_1_1614 Bool.false Bool.true (ec59007_1931_1_2810 p)

private theorem ec59007_1931_1_2818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1573 ec59007_1931_1_1605) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_2804 p (ec59007_1931_1_2809 p)

private theorem ec59007_1931_1_2819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) ec59007_1931_1_1687 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1931_1_1624 p) (Nat.add ec59007_1931_1_1679 ec59007_1931_1_1687) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1931_1_1705 p (ec59007_1931_1_2818 p)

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

private theorem ec59007_1931_1_2837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p))) ↦ ec59007_1931_1_1752 p (ec59007_1931_1_2824_q842 p (ec59007_1931_1_1713 p (ec59007_1931_1_2813 p (ec59007_1931_1_2784 p (ec59007_1931_1_2703 p (ec59007_1931_1_1674 p ec59007_1931_1_1458 ec59007_1931_1_1409 Bool.false Bool.false (ec59007_1931_1_1670 p ec59007_1931_1_1457 Bool.false (nat_lit 3276799) (ec59007_1931_1_2382 p (ec59007_1931_1_2828 p h))) (ec59007_1931_1_2742 p))))) (ec59007_1931_1_1674 p ec59007_1931_1_1613 ec59007_1931_1_1600 Bool.true Bool.true (ec59007_1931_1_1674 p ec59007_1931_1_1564 ec59007_1931_1_1535 Bool.false Bool.true (ec59007_1931_1_2677 p (ec59007_1931_1_1674 p ec59007_1931_1_1448 ec59007_1931_1_1444 Bool.false Bool.false (ec59007_1931_1_1670 p ec59007_1931_1_1447 Bool.false (nat_lit 3276799) (ec59007_1931_1_2628 p (ec59007_1931_1_2833 p h))) (ec59007_1931_1_1670 p ec59007_1931_1_1442 Bool.false (nat_lit 3276799) (ec59007_1931_1_2649 p (ec59007_1931_1_2831 p h))))) (ec59007_1931_1_2356 p (ec59007_1931_1_2480 p (ec59007_1931_1_1670 p ec59007_1931_1_1361 Bool.true (nat_lit 3276799) (ec59007_1931_1_2305 p (ec59007_1931_1_2827 p h)))))) (ec59007_1931_1_1674 p ec59007_1931_1_1542 ec59007_1931_1_1539 Bool.true Bool.false (ec59007_1931_1_1674 p ec59007_1931_1_1454 ec59007_1931_1_1473 Bool.false Bool.true (ec59007_1931_1_1670 p ec59007_1931_1_1451 Bool.false (nat_lit 3276799) (ec59007_1931_1_2633 p (ec59007_1931_1_2835 p h))) (ec59007_1931_1_2791 p)) (ec59007_1931_1_1674 p ec59007_1931_1_1415 ec59007_1931_1_1490 Bool.false Bool.false (ec59007_1931_1_1670 p ec59007_1931_1_1412 Bool.false (nat_lit 3276799) (ec59007_1931_1_2734 p (ec59007_1931_1_84 (nat_lit 1) (ec59007_1931_1_936 p) (ec59007_1931_1_877 p) (ec59007_1931_1_2832 p h) (ec59007_1931_1_2002 p (ec59007_1931_1_2819 p (ec59007_1931_1_2802 p (ec59007_1931_1_1632 p ec59007_1931_1_1567 ec59007_1931_1_1565 Bool.true Bool.true (ec59007_1931_1_1632 p ec59007_1931_1_1506 ec59007_1931_1_1502 Bool.false Bool.true (ec59007_1931_1_1632 p ec59007_1931_1_1414 ec59007_1931_1_1353 Bool.false Bool.false (ec59007_1931_1_1635 p ec59007_1931_1_1411 Bool.false (nat_lit 65535) (ec59007_1931_1_2303 p (ec59007_1931_1_2828 p h))) (ec59007_1931_1_2560 p)) (ec59007_1931_1_1632 p ec59007_1931_1_1359 ec59007_1931_1_1389 Bool.true Bool.false (ec59007_1931_1_2564 p (ec59007_1931_1_2834 p h)) (ec59007_1931_1_1635 p ec59007_1931_1_1383 Bool.false (nat_lit 65535) (ec59007_1931_1_2387 p (ec59007_1931_1_2833 p h))))) (ec59007_1931_1_1632 p ec59007_1931_1_1479 ec59007_1931_1_1514 Bool.false Bool.true (ec59007_1931_1_1632 p ec59007_1931_1_1370 ec59007_1931_1_1254 Bool.false Bool.false (ec59007_1931_1_1635 p ec59007_1931_1_1368 Bool.false (nat_lit 65535) (ec59007_1931_1_2485 p (ec59007_1931_1_2831 p h))) (ec59007_1931_1_2220 p)) (ec59007_1931_1_1632 p ec59007_1931_1_1264 ec59007_1931_1_1461 Bool.true Bool.true (ec59007_1931_1_1635 p ec59007_1931_1_1257 Bool.true (nat_lit 65535) (ec59007_1931_1_2155 p (ec59007_1931_1_2827 p h))) (ec59007_1931_1_1632 p ec59007_1931_1_1379 ec59007_1931_1_1128 Bool.false Bool.true (ec59007_1931_1_1635 p ec59007_1931_1_1373 Bool.false (nat_lit 65535) (ec59007_1931_1_2504 p (ec59007_1931_1_2835 p h))) (ec59007_1931_1_2605 p))))))))))) (ec59007_1931_1_1674 p ec59007_1931_1_1313 ec59007_1931_1_1386 Bool.false Bool.false (ec59007_1931_1_1670 p ec59007_1931_1_1307 Bool.false (nat_lit 3276799) (ec59007_1931_1_2603 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1931_1_365 p) (ec59007_1931_1_386 p) (OAI.NumberTheory.ABC.Cost.Final.width_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p)) (ec59007_1931_1_2836_q842 p h)))) (ec59007_1931_1_1670 p ec59007_1931_1_1382 Bool.false (nat_lit 3276799) (ec59007_1931_1_2749 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_1931_1_554 p) (ec59007_1931_1_365 p) Bool.false (nat_lit 300) (nat_lit 1) (ec59007_1931_1_550 p) ((by decide +kernel))).1 (ec59007_1931_1_2836_q842 p h)))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Enough primes for the price transfer. -/
lemma transfer_cost_le_card_primes_q842_oai :
    (1 + (Flat.width p.σ.scene.sites + 1) * 300 / (1 / (2 * p.σ.mstar))) *
      (10 * p.height none) ≤ p.primes.card := by
  rw [Params.height]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec59007_1931_1_1099 p) (ec59007_1931_1_131 p)) (ec59007_1931_1_2837 p))

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.transfer_cost_le_card_primes_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.transfer_cost_le_card_primes_q842_oai
