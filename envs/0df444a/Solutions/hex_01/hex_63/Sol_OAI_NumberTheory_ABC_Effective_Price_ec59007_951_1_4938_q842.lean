-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4938_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:32:53.646723+00:00
-- url     : https://prove2.me/submissions/b529504f-2304-4039-82d1-5cff220aaa97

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
import Definitions.hex_6c.hex_03.Def_OAIQ842AE014
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_1f.hex_d7.Thm_OAI_NumberTheory_ABC_Scale_N_pos_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_4a.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_2c.hex_36.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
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
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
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
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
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
instance instNeZeroNatN_1 : NeZero σ.N := ⟨σ.N_pos_q842.ne'⟩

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

private theorem ec59007_541_1_726 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (Nat.add ec59007_541_1_349 ec59007_541_1_519) ec59007_541_1_95 ec59007_541_1_58 (Nat.mul (nat_lit 5865) ec59007_541_1_138) (Nat.mul (nat_lit 256) ec59007_541_1_189) (ec59007_541_1_444 ec59007_541_1_52 ec59007_541_1_138 (nat_lit 5865) (ec59007_541_1_431 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624)) (ec59007_541_1_443 ec59007_541_1_28 ec59007_541_1_189 (nat_lit 256) (ec59007_541_1_439 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614)) (nat_lit 499) ((by decide +kernel)) (ec59007_541_1_440 ec59007_541_1_349 ec59007_541_1_519 Bool.true Bool.true (ec59007_541_1_441 ec59007_541_1_319 Bool.true (nat_lit 12799) (ec59007_541_1_442 ec59007_541_1_85 ec59007_541_1_57 ec59007_541_1_187 ec59007_541_1_234 (ec59007_541_1_493 (nat_lit 69) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_25 ec59007_541_1_223 (nat_lit 100) (ec59007_541_1_431 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (Nat.add ec59007_541_1_274 ec59007_541_1_293) ec59007_541_1_85 ec59007_541_1_57 (Nat.mul (nat_lit 69) ec59007_541_1_120) (Nat.mul (nat_lit 100) ec59007_541_1_181) (ec59007_541_1_462 ec59007_541_1_52 ec59007_541_1_120 (nat_lit 69) (ec59007_541_1_452 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_464 ec59007_541_1_25 ec59007_541_1_181 (nat_lit 100) (ec59007_541_1_447 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_460 ec59007_541_1_274 ec59007_541_1_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_460 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_162 ec59007_541_1_194 (ec59007_541_1_464 ec59007_541_1_52 ec59007_541_1_124 (nat_lit 69) (ec59007_541_1_447 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_462 ec59007_541_1_245 ec59007_541_1_159 (nat_lit 100) (ec59007_541_1_452 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_460 ec59007_541_1_281 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_460 ec59007_541_1_245 ec59007_541_1_25 ec59007_541_1_156 ec59007_541_1_192 (ec59007_541_1_447 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592) (ec59007_541_1_452 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_541_1_440 ec59007_541_1_332 ec59007_541_1_422 Bool.true Bool.false (ec59007_541_1_441 ec59007_541_1_309 Bool.true (nat_lit 99) (ec59007_541_1_442 ec59007_541_1_96 ec59007_541_1_62 ec59007_541_1_199 ec59007_541_1_221 (ec59007_541_1_493 (nat_lit 20493) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_26 ec59007_541_1_210 (nat_lit 1280) (ec59007_541_1_431 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (Nat.add ec59007_541_1_294 ec59007_541_1_301) ec59007_541_1_96 ec59007_541_1_62 (Nat.mul (nat_lit 20493) ec59007_541_1_105) (Nat.mul (nat_lit 1280) ec59007_541_1_198) (ec59007_541_1_381 ec59007_541_1_52 ec59007_541_1_105 (nat_lit 20493) (ec59007_541_1_374 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_382 ec59007_541_1_26 ec59007_541_1_198 (nat_lit 1280) (ec59007_541_1_372 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_370 ec59007_541_1_294 ec59007_541_1_301 Bool.true Bool.false (ec59007_541_1_379 ec59007_541_1_279 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_370 ec59007_541_1_96 ec59007_541_1_53 ec59007_541_1_147 ec59007_541_1_197 (ec59007_541_1_382 ec59007_541_1_52 ec59007_541_1_108 (nat_lit 20493) (ec59007_541_1_372 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_381 ec59007_541_1_27 ec59007_541_1_151 (nat_lit 12800) (ec59007_541_1_374 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (Nat.add ec59007_541_1_317 ec59007_541_1_304) ec59007_541_1_96 ec59007_541_1_53 (Nat.mul (nat_lit 20493) ec59007_541_1_157) (Nat.mul (nat_lit 12800) ec59007_541_1_130) (ec59007_541_1_466 ec59007_541_1_52 ec59007_541_1_157 (nat_lit 20493) (ec59007_541_1_448 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_465 ec59007_541_1_27 ec59007_541_1_130 (nat_lit 12800) (ec59007_541_1_458 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_461 ec59007_541_1_317 ec59007_541_1_304 Bool.true Bool.false (ec59007_541_1_463 ec59007_541_1_298 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_461 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_188 ec59007_541_1_202 (ec59007_541_1_465 ec59007_541_1_52 ec59007_541_1_165 (nat_lit 69) (ec59007_541_1_458 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_466 ec59007_541_1_245 ec59007_541_1_176 (nat_lit 100) (ec59007_541_1_448 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_541_1_463 ec59007_541_1_284 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_27) ec59007_541_1_205 ec59007_541_1_145 (ec59007_541_1_465 ec59007_541_1_245 ec59007_541_1_191 (nat_lit 594) (ec59007_541_1_458 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) (ec59007_541_1_466 ec59007_541_1_27 ec59007_541_1_126 (nat_lit 256) (ec59007_541_1_448 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_541_1_379 ec59007_541_1_285 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_27) ec59007_541_1_26 ec59007_541_1_186 ec59007_541_1_184 (ec59007_541_1_382 ec59007_541_1_27 ec59007_541_1_169 (nat_lit 10) (ec59007_541_1_372 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (ec59007_541_1_374 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_541_1_441 ec59007_541_1_412 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_541_1_60 ec59007_541_1_26) ec59007_541_1_28 ec59007_541_1_344 ec59007_541_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_541_1_437 ec59007_541_1_60 ec59007_541_1_26 ec59007_541_1_232 ec59007_541_1_206 (ec59007_541_1_443 ec59007_541_1_25 ec59007_541_1_220 (nat_lit 10) (ec59007_541_1_439 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (ec59007_541_1_439 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (ec59007_541_1_431 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))))))

private theorem ec59007_951_1_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_951_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_951_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_32 p)

private theorem ec59007_951_1_96 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (@LT.lt Real Real.instLT (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_951_1_1 p)

private theorem ec59007_951_1_100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_12 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_12 p)).1

private theorem ec59007_951_1_101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_88 p).1

private theorem ec59007_951_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_1 p)

private theorem ec59007_951_1_126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_951_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_1 p))) (And (@LT.lt Real Real.instLT (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_951_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_1 p))) (@LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_951_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_951_1_1 p)

private theorem ec59007_951_1_143 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_951_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_6 p).2.2.2.2.2

private theorem ec59007_951_1_184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_165 p).1

private theorem ec59007_951_1_191 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec59007_951_1_142 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec59007_951_1_142) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec59007_951_1_142) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec59007_951_1_142

private theorem ec59007_951_1_205 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec59007_951_1_143 (nat_lit 1)

private theorem ec59007_951_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) b → @Eq Real x y → @Eq Real a b :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec59007_951_1_167 p)

private theorem ec59007_951_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) x y)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add_q842 (ec59007_951_1_167 p)

private theorem ec59007_951_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (ec59007_951_1_114 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_114 p)

private theorem ec59007_951_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_167 p)

private theorem ec59007_951_1_286 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec59007_951_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_951_1_139)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec59007_951_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_951_1_139

private theorem ec59007_951_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_194 p)

private theorem ec59007_951_1_354 :
    ∀ (y : Real), @LE.le Real Real.instLE ec59007_951_1_168 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec59007_951_1_168 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_951_1_168

private theorem ec59007_951_1_356 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec59007_951_1_319 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec59007_951_1_319 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec59007_951_1_319

private theorem ec59007_951_1_359 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s ec59007_951_1_246 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_366 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec59007_951_1_333 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec59007_951_1_333 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec59007_951_1_333

private theorem ec59007_951_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_411 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_441 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_463 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_951_1_246 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_470 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324 → @LT.lt Real Real.instLT ec59007_951_1_324 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324

private theorem ec59007_951_1_482 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310 → @LE.le Real Real.instLE ec59007_951_1_310 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310

private theorem ec59007_951_1_493 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_389), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 s ec59007_951_1_389 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 586884) ec59007_951_1_389

private theorem ec59007_951_1_494 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_402) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_402 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1413640525254668) ec59007_951_1_402

private theorem ec59007_951_1_495 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_422) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_422 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1196957708) ec59007_951_1_422

private theorem ec59007_951_1_517 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_389) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 586884) ec59007_951_1_389

private theorem ec59007_951_1_523 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_402), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 s ec59007_951_1_402 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1413640525254668) ec59007_951_1_402

private theorem ec59007_951_1_525 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_402) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1413640525254668) ec59007_951_1_402 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1413640525254668) ec59007_951_1_402

private theorem ec59007_951_1_526 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_430) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_430 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1291068) ec59007_951_1_430

private theorem ec59007_951_1_530 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_430) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1291068) ec59007_951_1_430

private theorem ec59007_951_1_532 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_402) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_402 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1413640525254668) ec59007_951_1_402

private theorem ec59007_951_1_535 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_430) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1291068) ec59007_951_1_430 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1291068) ec59007_951_1_430

private theorem ec59007_951_1_552 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_422) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1196957708) ec59007_951_1_422

private theorem ec59007_951_1_553 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_422), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 s ec59007_951_1_422 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1196957708) ec59007_951_1_422

private theorem ec59007_951_1_557 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_389) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_389 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 586884) ec59007_951_1_389

private theorem ec59007_951_1_559 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_422) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_422 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1196957708) ec59007_951_1_422

private theorem ec59007_951_1_568 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_389) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_389 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 586884) ec59007_951_1_389

private theorem ec59007_951_1_577 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) ec59007_951_1_389) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 586884) ec59007_951_1_389 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 586884) ec59007_951_1_389

private theorem ec59007_951_1_580 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_430), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 s ec59007_951_1_430 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1291068) ec59007_951_1_430

private theorem ec59007_951_1_587 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) ec59007_951_1_430) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_430 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1291068) ec59007_951_1_430

private theorem ec59007_951_1_605 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) ec59007_951_1_422) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1196957708) ec59007_951_1_422 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1196957708) ec59007_951_1_422

private theorem ec59007_951_1_609 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) ec59007_951_1_402) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1413640525254668) ec59007_951_1_402

private theorem ec59007_951_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_96 p ec59007_951_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 100))).1

private theorem ec59007_951_1_633 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec59007_951_1_647 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_951_1_649 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec59007_951_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103 ((by decide +kernel))).2

private theorem ec59007_951_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LE.le Real Real.instLE (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_102 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_102 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_102 p)

private theorem ec59007_951_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_124 p ec59007_951_1_119 ((by decide +kernel))).2

private theorem ec59007_951_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_951_1_104 p) ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec59007_951_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_124 p ec59007_951_1_152 ((by decide +kernel))).2

private theorem ec59007_951_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_194 p)

private theorem ec59007_951_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_745 p).2.1

private theorem ec59007_951_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_748 p).2.1

private theorem ec59007_951_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_104 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_104 p) → @LE.le Real Real.instLE (ec59007_951_1_104 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_104 p) ec59007_951_1_103 ((by decide +kernel))).2

private theorem ec59007_951_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (ec59007_951_1_114 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_278 p ec59007_951_1_139 ((by decide +kernel))).2

private theorem ec59007_951_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_752 p).2.2.2.2

private theorem ec59007_951_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_1 p) (ec59007_951_1_104 p) (ec59007_951_1_184 p)

private theorem ec59007_951_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_812 p).2.1

private theorem ec59007_951_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_811 p).2.1

private theorem ec59007_951_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_951_1_317 (ec59007_951_1_194 p)) (ec59007_951_1_194 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_951_1_317 (ec59007_951_1_194 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec59007_951_1_890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_951_1_859 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_859 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_859 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_859 p))) (And (@LT.lt Real Real.instLT (ec59007_951_1_859 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_951_1_859 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_859 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_951_1_859 p))) (@LE.le Real Real.instLE (ec59007_951_1_859 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_951_1_859 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_951_1_859 p)

private theorem ec59007_951_1_896 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec59007_951_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 16) ec59007_951_1_168)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_951_1_302 ec59007_951_1_168 Bool.false (nat_lit 16) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 16))

private theorem ec59007_951_1_940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_922 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_951_1_922 p))) (ec59007_951_1_922 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_951_1_922 p)

private theorem ec59007_951_1_959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_922 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_940 p).1

private theorem ec59007_951_1_962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_951_1_922 p))) (ec59007_951_1_922 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_940 p).2

private theorem ec59007_951_1_988 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1003 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_150 ec59007_951_1_853 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1006 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_291 p (ec59007_951_1_895 p)

private theorem ec59007_951_1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_243 p) (ec59007_951_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_102 p) (ec59007_951_1_243 p) (ec59007_951_1_816 p)

private theorem ec59007_951_1_1072 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_951_1_875 ec59007_951_1_113) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_951_1_113) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_951_1_113) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_951_1_875 ec59007_951_1_113 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_951_1_1076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec59007_951_1_12 p)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_864 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec59007_951_1_12 p) (ec59007_951_1_864 p) (ec59007_951_1_165 p).2.1

private theorem ec59007_951_1_1078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1051 p).2.2.2.2

private theorem ec59007_951_1_1119 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_324 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec59007_951_1_324 ec59007_951_1_168 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec59007_951_1_142))

private theorem ec59007_951_1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1134 p) (ec59007_951_1_1134 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1134 p)

private theorem ec59007_951_1_1183 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_235 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1189 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1190 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_235 ec59007_951_1_1065 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1194 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_235 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_922 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_922 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_922 p)).2.1 (ec59007_951_1_747 p)

private theorem ec59007_951_1_1202 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1179

private theorem ec59007_951_1_1209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1179

private theorem ec59007_951_1_1217 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1218 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_260 ec59007_951_1_1090 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1221 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1227 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1224 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1224 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1228 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LE.le Real Real.instLE (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1129 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1129 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_1129 p)

private theorem ec59007_951_1_1235 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_1129 p) (ec59007_951_1_240 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1129 p) (ec59007_951_1_240 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_1129 p) (ec59007_951_1_240 p)

private theorem ec59007_951_1_1245 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1247 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_148 ec59007_951_1_1151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_897 p) (ec59007_951_1_895 p)

private theorem ec59007_951_1_1258 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1129 p) → @LE.le Real Real.instLE (ec59007_951_1_1129 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1129 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1129 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1232 p).2.2.2.2

private theorem ec59007_951_1_1268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_441 (ec59007_951_1_1150 p)

private theorem ec59007_951_1_1279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_375 (ec59007_951_1_1150 p)

private theorem ec59007_951_1_1280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_411 (ec59007_951_1_1150 p)

private theorem ec59007_951_1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1254 p).2.2.2.2

private theorem ec59007_951_1_1282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p) ec59007_951_1_246 (ec59007_951_1_1150 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_359 (ec59007_951_1_1150 p)

private theorem ec59007_951_1_1284 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_117 ec59007_951_1_1173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1285 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1290 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1272 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1272 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1272 p)

private theorem ec59007_951_1_1308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1272 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1272 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1272 p)

private theorem ec59007_951_1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_951_1_872 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec59007_951_1_169 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_951_1_872 p) (ec59007_951_1_169 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_951_1_168 (ec59007_951_1_169 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec59007_951_1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1078 p).1 (ec59007_951_1_100 p) (ec59007_951_1_631 p)

private theorem ec59007_951_1_1339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_144 (ec59007_951_1_1239 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)

private theorem ec59007_951_1_1347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)

private theorem ec59007_951_1_1348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)

private theorem ec59007_951_1_1359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1342 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1342 p)

private theorem ec59007_951_1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1342 p)

private theorem ec59007_951_1_1387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_951_1_918 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec59007_951_1_194 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_951_1_918 p) (ec59007_951_1_194 p) Bool.false (nat_lit 2) (nat_lit 0) (ec59007_951_1_889 p)

private theorem ec59007_951_1_1401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_1316 p) (ec59007_951_1_91 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1316 p) (ec59007_951_1_91 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_1316 p) (ec59007_951_1_91 p)

private theorem ec59007_951_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_930 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_929 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_930 p) (ec59007_951_1_929 p) (ec59007_951_1_287 p)

private theorem ec59007_951_1_1445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_291 p (ec59007_951_1_1333 p)

private theorem ec59007_951_1_1453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_369 ec59007_951_1_1283 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1460 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1463 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_941 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_951_1_941 p) (ec59007_951_1_114 p) (ec59007_951_1_65 p) (ec59007_951_1_959 p)

private theorem ec59007_951_1_1470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_279 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1471 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_279 ec59007_951_1_1346 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1473 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_239 ec59007_951_1_1338 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_279 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_239 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1448 p).2.2.2.2

private theorem ec59007_951_1_1490 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_239 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1498 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1469

private theorem ec59007_951_1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) ec59007_951_1_444 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) (Nat.mul (Nat.succ n) ec59007_951_1_444) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1342 p) ec59007_951_1_444

private theorem ec59007_951_1_1502 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1504 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1488 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1488 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1505 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1508 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1469

private theorem ec59007_951_1_1510 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_163 ec59007_951_1_1399 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 490704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 490704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_223 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p)

private theorem ec59007_951_1_1512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p)

private theorem ec59007_951_1_1513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 490704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 490704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p)

private theorem ec59007_951_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 490704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 490704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 490704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_223 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p)

private theorem ec59007_951_1_1517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_218 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p)

private theorem ec59007_951_1_1520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) ec59007_951_1_223 (ec59007_951_1_1370 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p)

private theorem ec59007_951_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_218 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p)

private theorem ec59007_951_1_1535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) ec59007_951_1_218 (ec59007_951_1_1369 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p)

private theorem ec59007_951_1_1544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_930 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_194 p) (ec59007_951_1_930 p) (ec59007_951_1_1076 p)

private theorem ec59007_951_1_1545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1526 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1526 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1526 p)

private theorem ec59007_951_1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1526 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1526 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1526 p)

private theorem ec59007_951_1_1548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1516 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1516 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1516 p)

private theorem ec59007_951_1_1549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1526 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1526 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1526 p)

private theorem ec59007_951_1_1550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1516 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1516 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1516 p)

private theorem ec59007_951_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1516 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1516 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1516 p)

private theorem ec59007_951_1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1547 p) (ec59007_951_1_1547 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1547 p)

private theorem ec59007_951_1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_167 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_470 (ec59007_951_1_167 p) ec59007_951_1_1119 (ec59007_951_1_191 (ec59007_951_1_32 p) (OAI.NumberTheory.ABC.Scale.mstar_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1

private theorem ec59007_951_1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_226 (ec59007_951_1_1422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_252 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p)

private theorem ec59007_951_1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_226 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_252 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p)

private theorem ec59007_951_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p)

private theorem ec59007_951_1_1600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_226 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) ec59007_951_1_252 (ec59007_951_1_1429 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p)

private theorem ec59007_951_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1601 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1601 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1601 p)

private theorem ec59007_951_1_1647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_88 p).2 (ec59007_951_1_1576 p)

private theorem ec59007_951_1_1648 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_68 ec59007_951_1_398 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003

private theorem ec59007_951_1_1667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_1551 p)

private theorem ec59007_951_1_1686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1667 p).2.2.2.2

private theorem ec59007_951_1_1687 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_1158) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_951_1_1158 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_951_1_1072

private theorem ec59007_951_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_922 p) (ec59007_951_1_984 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_984 p) (ec59007_951_1_922 p) (ec59007_951_1_962 p)

private theorem ec59007_951_1_1706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1694 p) (ec59007_951_1_1694 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1694 p)

private theorem ec59007_951_1_1710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) ec59007_951_1_215 (ec59007_951_1_1610 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)

private theorem ec59007_951_1_1711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 706819010068484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 706819010068484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_215 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)

private theorem ec59007_951_1_1712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 706819010068484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 706819010068484) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)

private theorem ec59007_951_1_1716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 706819010068484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 706819010068484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 706819010068484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_215 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)

private theorem ec59007_951_1_1719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1713 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1713 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1713 p)

private theorem ec59007_951_1_1721 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_518) :=
  ec59007_951_1_1465 ec59007_951_1_168 ec59007_951_1_518

private theorem ec59007_951_1_1725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1713 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1713 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1713 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1713 p)

private theorem ec59007_951_1_1739 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 d t :=
  ec59007_951_1_375 ec59007_951_1_1624

private theorem ec59007_951_1_1741 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_246 ec59007_951_1_1624 :=
  ec59007_951_1_359 ec59007_951_1_1624

private theorem ec59007_951_1_1742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  ec59007_951_1_411 ec59007_951_1_1624

private theorem ec59007_951_1_1743 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  ec59007_951_1_441 ec59007_951_1_1624

private theorem ec59007_951_1_1757 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1745

private theorem ec59007_951_1_1760 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1745

private theorem ec59007_951_1_1771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_441 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_246 (ec59007_951_1_1669 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_359 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_375 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_411 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_220 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)

private theorem ec59007_951_1_1789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1780 p)

private theorem ec59007_951_1_1790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1780 p)

private theorem ec59007_951_1_1791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_220 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)

private theorem ec59007_951_1_1792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)

private theorem ec59007_951_1_1793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) ec59007_951_1_220 (ec59007_951_1_1670 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)

private theorem ec59007_951_1_1797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1787 p)

private theorem ec59007_951_1_1800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1787 p)

private theorem ec59007_951_1_1803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1787 p)

private theorem ec59007_951_1_1807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1787 p)

private theorem ec59007_951_1_1814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) ec59007_951_1_449 (ec59007_951_1_1675 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p)

private theorem ec59007_951_1_1816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p)

private theorem ec59007_951_1_1817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) ec59007_951_1_640 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) ec59007_951_1_888 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) (Nat.add ec59007_951_1_640 ec59007_951_1_888) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1342 p) ec59007_951_1_640 ec59007_951_1_888

private theorem ec59007_951_1_1820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_449 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p)

private theorem ec59007_951_1_1821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10785202188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10785202188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10785202188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_449 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p)

private theorem ec59007_951_1_1831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1818 p)

private theorem ec59007_951_1_1859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) ec59007_951_1_212 (ec59007_951_1_1766 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p)

private theorem ec59007_951_1_1869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413638011224076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413638011224076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_212 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p)

private theorem ec59007_951_1_1870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413638011224076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413638011224076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p)

private theorem ec59007_951_1_1873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413638011224076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413638011224076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413638011224076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_212 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p)

private theorem ec59007_951_1_1875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1871 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1871 p)

private theorem ec59007_951_1_1893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1713 p) ec59007_951_1_168 ec59007_951_1_403 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1713 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_403) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1713 p) ec59007_951_1_168 ec59007_951_1_403

private theorem ec59007_951_1_1925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_969 p) (ec59007_951_1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_351 p) (ec59007_951_1_969 p) (ec59007_951_1_1544 p)

private theorem ec59007_951_1_1941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) ec59007_951_1_168 ec59007_951_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1787 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1800 p ec59007_951_1_168 ec59007_951_1_358

private theorem ec59007_951_1_2009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_975 p) (ec59007_951_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_969 p) (ec59007_951_1_975 p) (ec59007_951_1_1430 p)

private theorem ec59007_951_1_2014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_107 ec59007_951_1_858 :=
  ec59007_951_1_1189 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190

private theorem ec59007_951_1_2038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) ec59007_951_1_389 (ec59007_951_1_1975 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_493 (ec59007_951_1_1975 p)

private theorem ec59007_951_1_2040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_389 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_557 (ec59007_951_1_1975 p)

private theorem ec59007_951_1_2041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_517 (ec59007_951_1_1975 p)

private theorem ec59007_951_1_2043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_389 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_568 (ec59007_951_1_1975 p)

private theorem ec59007_951_1_2044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2039 p)

private theorem ec59007_951_1_2045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2039 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2039 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2039 p)

private theorem ec59007_951_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2039 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2039 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2039 p)

private theorem ec59007_951_1_2050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2039 p)

private theorem ec59007_951_1_2051 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_161 ec59007_951_1_898 :=
  ec59007_951_1_1221 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220

private theorem ec59007_951_1_2060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_330 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_482 (ec59007_951_1_330 p) ec59007_951_1_633 (ec59007_951_1_354 (ec59007_951_1_167 p) (ec59007_951_1_1647 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)

private theorem ec59007_951_1_2061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_288 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_482 (ec59007_951_1_288 p) ec59007_951_1_633 (ec59007_951_1_354 (ec59007_951_1_178 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_50 p)).2 (ec59007_951_1_470 (ec59007_951_1_178 p) ec59007_951_1_1119 (ec59007_951_1_191 (ec59007_951_1_50 p) (OAI.NumberTheory.ABC.Scale.N_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)

private theorem ec59007_951_1_2089 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_45 ec59007_951_1_1014 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247

private theorem ec59007_951_1_2096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_1501 p) (ec59007_951_1_1551 p)

private theorem ec59007_951_1_2099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p) ec59007_951_1_134 (ec59007_951_1_949 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1279 p ec59007_951_1_134 (ec59007_951_1_102 p) (ec59007_951_1_949 p) (ec59007_951_1_1282 p)

private theorem ec59007_951_1_2106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_61 ec59007_951_1_521 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284

private theorem ec59007_951_1_2125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38445252736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38445252736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_230 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)

private theorem ec59007_951_1_2126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38445252736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38445252736) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)

private theorem ec59007_951_1_2129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38445252736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38445252736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38445252736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_230 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)

private theorem ec59007_951_1_2130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) ec59007_951_1_230 (ec59007_951_1_2091 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)

private theorem ec59007_951_1_2132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2128 p)

private theorem ec59007_951_1_2135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2128 p)

private theorem ec59007_951_1_2136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2128 p)

private theorem ec59007_951_1_2137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2128 p)

private theorem ec59007_951_1_2151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1485 p).1 (ec59007_951_1_100 p) ((ec59007_951_1_1281 p).1 (ec59007_951_1_96 p ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 10))).1 (ec59007_951_1_631 p))

private theorem ec59007_951_1_2173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_389 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_557 (ec59007_951_1_2105 p)

private theorem ec59007_951_1_2175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_517 (ec59007_951_1_2105 p)

private theorem ec59007_951_1_2176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) ec59007_951_1_389 (ec59007_951_1_2105 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_493 (ec59007_951_1_2105 p)

private theorem ec59007_951_1_2178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 586884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 586884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 586884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_389 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_568 (ec59007_951_1_2105 p)

private theorem ec59007_951_1_2179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2177 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2177 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2177 p)

private theorem ec59007_951_1_2181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2177 p)

private theorem ec59007_951_1_2182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2177 p)

private theorem ec59007_951_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_30 (ec59007_951_1_636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_30 (ec59007_951_1_975 p) (ec59007_951_1_636 p) (ec59007_951_1_1339 p)

private theorem ec59007_951_1_2185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2177 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2177 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2177 p)

private theorem ec59007_951_1_2186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_144 ec59007_951_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1347 p ec59007_951_1_30 (ec59007_951_1_975 p) (ec59007_951_1_636 p) (ec59007_951_1_1339 p)

private theorem ec59007_951_1_2189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41314176) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41314176) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)

private theorem ec59007_951_1_2190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41314176) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41314176) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_426 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)

private theorem ec59007_951_1_2195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41314176) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41314176) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41314176) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_426 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)

private theorem ec59007_951_1_2198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) ec59007_951_1_426 (ec59007_951_1_2119 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)

private theorem ec59007_951_1_2201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2188 p)

private theorem ec59007_951_1_2203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2188 p)

private theorem ec59007_951_1_2207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2188 p)

private theorem ec59007_951_1_2208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2188 p)

private theorem ec59007_951_1_2209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2188 p)

private theorem ec59007_951_1_2217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2212 p) (ec59007_951_1_2212 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_2212 p)

private theorem ec59007_951_1_2228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) ec59007_951_1_168 ec59007_951_1_425 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2132 p ec59007_951_1_168 ec59007_951_1_425

private theorem ec59007_951_1_2249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_2121 p) (ec59007_951_1_918 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_2121 p) (ec59007_951_1_918 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_2121 p) (ec59007_951_1_918 p)

private theorem ec59007_951_1_2268 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_245 ec59007_951_1_1103 :=
  ec59007_951_1_1445 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456

private theorem ec59007_951_1_2279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_654) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2208 p ec59007_951_1_168 ec59007_951_1_654

private theorem ec59007_951_1_2285 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_75 ec59007_951_1_397 :=
  ec59007_951_1_1189 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014

private theorem ec59007_951_1_2295 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_151 ec59007_951_1_1170 :=
  ec59007_951_1_1493 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471

private theorem ec59007_951_1_2296 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_118 ec59007_951_1_1167 :=
  ec59007_951_1_1483 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473

private theorem ec59007_951_1_2302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_530 (ec59007_951_1_2266 p)

private theorem ec59007_951_1_2305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_430 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_526 (ec59007_951_1_2266 p)

private theorem ec59007_951_1_2306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_430 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_587 (ec59007_951_1_2266 p)

private theorem ec59007_951_1_2307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) ec59007_951_1_430 (ec59007_951_1_2266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_580 (ec59007_951_1_2266 p)

private theorem ec59007_951_1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2301 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2301 p)

private theorem ec59007_951_1_2317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2301 p)

private theorem ec59007_951_1_2319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2301 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2301 p)

private theorem ec59007_951_1_2320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2301 p)

private theorem ec59007_951_1_2321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2301 p)

private theorem ec59007_951_1_2332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) ec59007_951_1_137 (ec59007_951_1_1185 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1513 p ec59007_951_1_137 (ec59007_951_1_102 p) (ec59007_951_1_1185 p) (ec59007_951_1_1520 p)

private theorem ec59007_951_1_2336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) ec59007_951_1_112 (ec59007_951_1_1182 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1512 p ec59007_951_1_112 (ec59007_951_1_102 p) (ec59007_951_1_1182 p) (ec59007_951_1_1542 p)

private theorem ec59007_951_1_2337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_37 ec59007_951_1_507 :=
  ec59007_951_1_1221 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051

private theorem ec59007_951_1_2344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_22 ec59007_951_1_534 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510

private theorem ec59007_951_1_2355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_422 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_559 (ec59007_951_1_2293 p)

private theorem ec59007_951_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) ec59007_951_1_422 (ec59007_951_1_2293 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_553 (ec59007_951_1_2293 p)

private theorem ec59007_951_1_2358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_552 (ec59007_951_1_2293 p)

private theorem ec59007_951_1_2361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_422 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_495 (ec59007_951_1_2293 p)

private theorem ec59007_951_1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2360 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2360 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2360 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2360 p)

private theorem ec59007_951_1_2377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec59007_951_1_275 p) (ec59007_951_1_2335 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_275 p) (ec59007_951_1_2335 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec59007_951_1_275 p) (ec59007_951_1_2335 p)

private theorem ec59007_951_1_2397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) ec59007_951_1_162 (ec59007_951_1_943 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1598 p ec59007_951_1_162 (ec59007_951_1_975 p) (ec59007_951_1_943 p) (ec59007_951_1_1608 p)

private theorem ec59007_951_1_2398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_110 (ec59007_951_1_1216 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1596 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p)

private theorem ec59007_951_1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84577878272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84577878272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_257 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)

private theorem ec59007_951_1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) ec59007_951_1_257 (ec59007_951_1_2367 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)

private theorem ec59007_951_1_2412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84577878272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84577878272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_257 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)

private theorem ec59007_951_1_2414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84577878272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84577878272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84577878272) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)

private theorem ec59007_951_1_2420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2409 p)

private theorem ec59007_951_1_2421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2409 p)

private theorem ec59007_951_1_2422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2409 p)

private theorem ec59007_951_1_2424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2409 p)

private theorem ec59007_951_1_2448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1150 p) ec59007_951_1_11 ec59007_951_1_538 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1279 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2099 p)

private theorem ec59007_951_1_2455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_430 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_526 (ec59007_951_1_2392 p)

private theorem ec59007_951_1_2457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_430 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_587 (ec59007_951_1_2392 p)

private theorem ec59007_951_1_2458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1291068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1291068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1291068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_530 (ec59007_951_1_2392 p)

private theorem ec59007_951_1_2459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) ec59007_951_1_430 (ec59007_951_1_2392 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_580 (ec59007_951_1_2392 p)

private theorem ec59007_951_1_2461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2454 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2454 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2454 p)

private theorem ec59007_951_1_2462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2454 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2454 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2454 p)

private theorem ec59007_951_1_2464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2454 p)

private theorem ec59007_951_1_2465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2454 p)

private theorem ec59007_951_1_2474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_552 (ec59007_951_1_2423 p)

private theorem ec59007_951_1_2475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) ec59007_951_1_422 (ec59007_951_1_2423 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_553 (ec59007_951_1_2423 p)

private theorem ec59007_951_1_2476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_422 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_495 (ec59007_951_1_2423 p)

private theorem ec59007_951_1_2478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1196957708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1196957708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1196957708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_422 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_559 (ec59007_951_1_2423 p)

private theorem ec59007_951_1_2479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2477 p)

private theorem ec59007_951_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2477 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2477 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2477 p)

private theorem ec59007_951_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_144 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1348 p (nat_lit 1) (ec59007_951_1_242 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec59007_951_1_2184 p)

private theorem ec59007_951_1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_951_1_311 (ec59007_951_1_2417 p)) (ec59007_951_1_2417 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_951_1_311 (ec59007_951_1_2417 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec59007_951_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) ec59007_951_1_168 ec59007_951_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2409 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168) (Nat.mul n ec59007_951_1_378) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2424 p ec59007_951_1_168 ec59007_951_1_378

private theorem ec59007_951_1_2507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec59007_951_1_302 (ec59007_951_1_2489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_302 (ec59007_951_1_2489 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec59007_951_1_302 (ec59007_951_1_2489 p)

private theorem ec59007_951_1_2511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) ec59007_951_1_158 (ec59007_951_1_1142 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1712 p ec59007_951_1_158 (ec59007_951_1_904 p) (ec59007_951_1_1142 p) (ec59007_951_1_1710 p)

private theorem ec59007_951_1_2523 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_134 ec59007_951_1_894 :=
  ec59007_951_1_1739 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741

private theorem ec59007_951_1_2527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (b : Real), (@LE.le Real Real.instLE (ec59007_951_1_2522 p) b → False) → @LT.lt Real Real.instLT b (ec59007_951_1_2522 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_951_1_2522 p)

private theorem ec59007_951_1_2550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_134 (ec59007_951_1_949 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1779 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p)

private theorem ec59007_951_1_2554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) ec59007_951_1_141 (ec59007_951_1_1223 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1792 p ec59007_951_1_141 (ec59007_951_1_922 p) (ec59007_951_1_1223 p) (ec59007_951_1_1793 p)

private theorem ec59007_951_1_2558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) ec59007_951_1_266 (ec59007_951_1_1397 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1816 p ec59007_951_1_266 (ec59007_951_1_330 p) (ec59007_951_1_1397 p) (ec59007_951_1_1814 p)

private theorem ec59007_951_1_2563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1134 p) (ec59007_951_1_903 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_918 p) (ec59007_951_1_292 p) (ec59007_951_1_1134 p) (ec59007_951_1_903 p) (ec59007_951_1_1154 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_q842 (ec59007_951_1_167 p) (nat_lit 2) (ec59007_951_1_194 p) (ec59007_951_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_882 p))) (ec59007_951_1_1387 p)

private theorem ec59007_951_1_2570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_224 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)

private theorem ec59007_951_1_2572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) ec59007_951_1_224 (ec59007_951_1_2557 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)

private theorem ec59007_951_1_2573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_224 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)

private theorem ec59007_951_1_2574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037256) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)

private theorem ec59007_951_1_2578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec59007_951_1_2522 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_902 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_2522 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_902 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_2522 p) → @LE.le Real Real.instLE (ec59007_951_1_2522 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_902 p) → @LE.le Real Real.instLE (ec59007_951_1_902 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_902 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_2522 p) (ec59007_951_1_902 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_2522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_902 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_2522 p) (ec59007_951_1_902 p)).2.2.2.2.2.2

private theorem ec59007_951_1_2579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2571 p)

private theorem ec59007_951_1_2580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_108 ec59007_951_1_891 :=
  ec59007_951_1_1445 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268

private theorem ec59007_951_1_2581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2571 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2571 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2571 p)

private theorem ec59007_951_1_2598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) ec59007_951_1_135 (ec59007_951_1_1371 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1870 p ec59007_951_1_135 (ec59007_951_1_882 p) (ec59007_951_1_1371 p) (ec59007_951_1_1859 p)

private theorem ec59007_951_1_2615 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_29 ec59007_951_1_492 :=
  ec59007_951_1_1483 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296

private theorem ec59007_951_1_2618 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_54 ec59007_951_1_621 :=
  ec59007_951_1_1493 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295

private theorem ec59007_951_1_2628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_194 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_930 p) (ec59007_951_1_194 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_929 p) (ec59007_951_1_930 p) ((ec59007_951_1_812 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_941 p) (ec59007_951_1_114 p) (ec59007_951_1_959 p) (ec59007_951_1_65 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_930 p) (ec59007_951_1_929 p) (ec59007_951_1_287 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_194 p) (ec59007_951_1_930 p) (ec59007_951_1_1076 p))

private theorem ec59007_951_1_2630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) ec59007_951_1_9 (ec59007_951_1_1022 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1512 p ec59007_951_1_9 ec59007_951_1_168 (ec59007_951_1_1022 p) (ec59007_951_1_2336 p)

private theorem ec59007_951_1_2631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) ec59007_951_1_20 ec59007_951_1_513 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1513 p ec59007_951_1_20 (ec59007_951_1_927 p) ec59007_951_1_513 (ec59007_951_1_2332 p)

private theorem ec59007_951_1_2632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) ec59007_951_1_43 ec59007_951_1_565 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1598 p ec59007_951_1_43 (ec59007_951_1_242 p) ec59007_951_1_565 (ec59007_951_1_2397 p)

private theorem ec59007_951_1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_27 ec59007_951_1_579 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1596 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p)

private theorem ec59007_951_1_2672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_11 ec59007_951_1_538 :=
  ec59007_951_1_1739 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523

private theorem ec59007_951_1_2678 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_66 ec59007_951_1_584 :=
  ec59007_951_1_1445 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580

private theorem ec59007_951_1_2681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) ec59007_951_1_25 ec59007_951_1_610 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1712 p ec59007_951_1_25 (ec59007_951_1_882 p) ec59007_951_1_610 (ec59007_951_1_2511 p)

private theorem ec59007_951_1_2683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) ec59007_951_1_213 (ec59007_951_1_1406 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2041 p ec59007_951_1_213 (ec59007_951_1_1145 p) (ec59007_951_1_1406 p) (ec59007_951_1_2038 p)

private theorem ec59007_951_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_11 ec59007_951_1_538 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1779 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p)

private theorem ec59007_951_1_2691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2514030604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2514030604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_361 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)

private theorem ec59007_951_1_2692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2514030604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2514030604) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)

private theorem ec59007_951_1_2695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) ec59007_951_1_361 (ec59007_951_1_2684 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)

private theorem ec59007_951_1_2698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2514030604) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2514030604) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2514030604) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_361 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)

private theorem ec59007_951_1_2699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2693 p)

private theorem ec59007_951_1_2700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2693 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2693 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2693 p)

private theorem ec59007_951_1_2715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) ec59007_951_1_57 ec59007_951_1_490 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1792 p ec59007_951_1_57 (ec59007_951_1_971 p) ec59007_951_1_490 (ec59007_951_1_2554 p)

private theorem ec59007_951_1_2717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2693 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_558 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2693 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_558) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2693 p) ec59007_951_1_168 ec59007_951_1_558

private theorem ec59007_951_1_2726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_194 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_814 p).2.2.2.2.2.2.1 ((ec59007_951_1_752 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_2628 p))

private theorem ec59007_951_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) ec59007_951_1_145 (ec59007_951_1_976 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1816 p ec59007_951_1_145 (ec59007_951_1_904 p) (ec59007_951_1_976 p) (ec59007_951_1_2558 p)

private theorem ec59007_951_1_2735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) ec59007_951_1_105 (ec59007_951_1_1616 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2126 p ec59007_951_1_105 (ec59007_951_1_1314 p) (ec59007_951_1_1616 p) (ec59007_951_1_2130 p)

private theorem ec59007_951_1_2741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_369 (nat_lit 1)) :=
  ec59007_951_1_1446 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_951_1_2678

private theorem ec59007_951_1_2743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) ec59007_951_1_23 ec59007_951_1_496 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1870 p ec59007_951_1_23 (ec59007_951_1_1134 p) ec59007_951_1_496 (ec59007_951_1_2598 p)

private theorem ec59007_951_1_2750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) ec59007_951_1_402 (ec59007_951_1_2738 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_523 (ec59007_951_1_2738 p)

private theorem ec59007_951_1_2752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_402 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_494 (ec59007_951_1_2738 p)

private theorem ec59007_951_1_2755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_609 (ec59007_951_1_2738 p)

private theorem ec59007_951_1_2756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_402 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_532 (ec59007_951_1_2738 p)

private theorem ec59007_951_1_2757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2754 p)

private theorem ec59007_951_1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2754 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2754 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2754 p)

private theorem ec59007_951_1_2762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) ec59007_951_1_213 (ec59007_951_1_2029 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2175 p ec59007_951_1_213 (ec59007_951_1_330 p) (ec59007_951_1_2029 p) (ec59007_951_1_2176 p)

private theorem ec59007_951_1_2764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_215 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1716 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 706819010068484)) (ec59007_951_1_2681 p)

private theorem ec59007_951_1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) ec59007_951_1_238 (ec59007_951_1_1940 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2189 p ec59007_951_1_238 (ec59007_951_1_927 p) (ec59007_951_1_1940 p) (ec59007_951_1_2198 p)

private theorem ec59007_951_1_2770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_402 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_494 (ec59007_951_1_2760 p)

private theorem ec59007_951_1_2771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_609 (ec59007_951_1_2760 p)

private theorem ec59007_951_1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) ec59007_951_1_402 (ec59007_951_1_2760 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_523 (ec59007_951_1_2760 p)

private theorem ec59007_951_1_2774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1413640525254668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1413640525254668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1413640525254668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_402 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_532 (ec59007_951_1_2760 p)

private theorem ec59007_951_1_2776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2769 p)

private theorem ec59007_951_1_2778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2754 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_744 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2754 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_744) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2754 p) ec59007_951_1_168 ec59007_951_1_744

private theorem ec59007_951_1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_248 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p)

private theorem ec59007_951_1_2782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) ec59007_951_1_248 (ec59007_951_1_2775 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p)

private theorem ec59007_951_1_2783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037284) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p)

private theorem ec59007_951_1_2784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11309124202037284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11309124202037284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11309124202037284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_248 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p)

private theorem ec59007_951_1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2781 p)

private theorem ec59007_951_1_2795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_220 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1788 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec59007_951_1_2715 p)

private theorem ec59007_951_1_2801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_282 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)

private theorem ec59007_951_1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_282 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)

private theorem ec59007_951_1_2805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)

private theorem ec59007_951_1_2806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) ec59007_951_1_282 (ec59007_951_1_2797 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)

private theorem ec59007_951_1_2813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) ec59007_951_1_74 ec59007_951_1_550 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1816 p ec59007_951_1_74 (ec59007_951_1_351 p) ec59007_951_1_550 (ec59007_951_1_2730 p)

private theorem ec59007_951_1_2820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) ec59007_951_1_116 (ec59007_951_1_1187 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2041 p ec59007_951_1_116 (ec59007_951_1_351 p) (ec59007_951_1_1187 p) (ec59007_951_1_2683 p)

private theorem ec59007_951_1_2824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) ec59007_951_1_229 (ec59007_951_1_1939 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2302 p ec59007_951_1_229 (ec59007_951_1_1352 p) (ec59007_951_1_1939 p) (ec59007_951_1_2307 p)

private theorem ec59007_951_1_2835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) ec59007_951_1_261 (ec59007_951_1_2142 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2358 p ec59007_951_1_261 (ec59007_951_1_912 p) (ec59007_951_1_2142 p) (ec59007_951_1_2357 p)

private theorem ec59007_951_1_2842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) (Nat.add ec59007_951_1_440 ec59007_951_1_413) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1342 p) (ec59007_951_1_431 p) (ec59007_951_1_975 p) ec59007_951_1_440 ec59007_951_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1342 p) (ec59007_951_1_242 p) ec59007_951_1_258 (nat_lit 6) (ec59007_951_1_1347 p (nat_lit 1) (ec59007_951_1_242 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec59007_951_1_2184 p))) (ec59007_951_1_1348 p ec59007_951_1_30 (ec59007_951_1_975 p) (ec59007_951_1_636 p) (ec59007_951_1_1339 p)) (ec59007_951_1_817 p)

private theorem ec59007_951_1_2843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1547 p) (ec59007_951_1_1668 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_1316 p) (ec59007_951_1_1252 p) (ec59007_951_1_1547 p) (ec59007_951_1_1668 p) (ec59007_951_1_1554 p) (ec59007_951_1_273 p (ec59007_951_1_1129 p) (ec59007_951_1_288 p) (ec59007_951_1_1314 p) (ec59007_951_1_912 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1314 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_912 p))) (ec59007_951_1_1238 p)

private theorem ec59007_951_1_2850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) ec59007_951_1_155 (ec59007_951_1_1898 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2414 p ec59007_951_1_155 (ec59007_951_1_1755 p) (ec59007_951_1_1898 p) (ec59007_951_1_2411 p)

private theorem ec59007_951_1_2856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) ec59007_951_1_229 (ec59007_951_1_2294 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2458 p ec59007_951_1_229 (ec59007_951_1_330 p) (ec59007_951_1_2294 p) (ec59007_951_1_2459 p)

private theorem ec59007_951_1_2858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) ec59007_951_1_82 ec59007_951_1_583 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2126 p ec59007_951_1_82 (ec59007_951_1_1336 p) ec59007_951_1_583 (ec59007_951_1_2735 p)

private theorem ec59007_951_1_2864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) ec59007_951_1_261 (ec59007_951_1_2275 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2474 p ec59007_951_1_261 (ec59007_951_1_854 p) (ec59007_951_1_2275 p) (ec59007_951_1_2475 p)

private theorem ec59007_951_1_2866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec59007_951_1_2489 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 8) (ec59007_951_1_2417 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_951_1_2489 p) (ec59007_951_1_2417 p) Bool.false (nat_lit 8) (nat_lit 0) (ec59007_951_1_2486 p)

private theorem ec59007_951_1_2875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1694 p) (ec59007_951_1_1804 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_1501 p) (ec59007_951_1_1409 p) (ec59007_951_1_1694 p) (ec59007_951_1_1804 p) (ec59007_951_1_1706 p) (ec59007_951_1_273 p (ec59007_951_1_1316 p) (ec59007_951_1_102 p) (ec59007_951_1_1547 p) (ec59007_951_1_854 p) (ec59007_951_1_1554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_854 p))) (ec59007_951_1_1401 p)

private theorem ec59007_951_1_2878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_1975 p) ec59007_951_1_71 ec59007_951_1_539 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2041 p ec59007_951_1_71 (ec59007_951_1_926 p) ec59007_951_1_539 (ec59007_951_1_2820 p)

private theorem ec59007_951_1_2881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) ec59007_951_1_147 (ec59007_951_1_1188 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2189 p ec59007_951_1_147 (ec59007_951_1_1352 p) (ec59007_951_1_1188 p) (ec59007_951_1_2767 p)

private theorem ec59007_951_1_2883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) ec59007_951_1_116 (ec59007_951_1_1620 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2175 p ec59007_951_1_116 (ec59007_951_1_1145 p) (ec59007_951_1_1620 p) (ec59007_951_1_2762 p)

private theorem ec59007_951_1_2896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_230 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2129 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38445252736)) (ec59007_951_1_2858 p)

private theorem ec59007_951_1_2898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) ec59007_951_1_160 ec59007_951_1_965 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2574 p ec59007_951_1_160 (ec59007_951_1_2489 p) ec59007_951_1_965 (ec59007_951_1_2572 p)

private theorem ec59007_951_1_2906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) ec59007_951_1_136 (ec59007_951_1_978 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2302 p ec59007_951_1_136 (ec59007_951_1_1578 p) (ec59007_951_1_978 p) (ec59007_951_1_2824 p)

private theorem ec59007_951_1_2921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) ec59007_951_1_123 (ec59007_951_1_1767 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2358 p ec59007_951_1_123 (ec59007_951_1_1314 p) (ec59007_951_1_1767 p) (ec59007_951_1_2835 p)

private theorem ec59007_951_1_2923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) ec59007_951_1_16 (ec59007_951_1_1029 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2189 p ec59007_951_1_16 ec59007_951_1_168 (ec59007_951_1_1029 p) (ec59007_951_1_2881 p)

private theorem ec59007_951_1_2924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_426 ec59007_951_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2190 p ec59007_951_1_16 ec59007_951_1_168 (ec59007_951_1_1029 p) (ec59007_951_1_2881 p)

private theorem ec59007_951_1_2926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) ec59007_951_1_4 ec59007_951_1_543 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2414 p ec59007_951_1_4 (ec59007_951_1_1726 p) ec59007_951_1_543 (ec59007_951_1_2850 p)

private theorem ec59007_951_1_2931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 586884) ec59007_951_1_389 (ec59007_951_1_2105 p) ec59007_951_1_71 ec59007_951_1_539 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2175 p ec59007_951_1_71 (ec59007_951_1_1336 p) ec59007_951_1_539 (ec59007_951_1_2883 p)

private theorem ec59007_951_1_2954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) ec59007_951_1_136 (ec59007_951_1_1786 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2458 p ec59007_951_1_136 (ec59007_951_1_1755 p) (ec59007_951_1_1786 p) (ec59007_951_1_2856 p)

private theorem ec59007_951_1_2955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) ec59007_951_1_123 (ec59007_951_1_1879 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2474 p ec59007_951_1_123 (ec59007_951_1_1547 p) (ec59007_951_1_1879 p) (ec59007_951_1_2864 p)

private theorem ec59007_951_1_2956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2266 p) ec59007_951_1_10 ec59007_951_1_574 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2302 p ec59007_951_1_10 (ec59007_951_1_351 p) ec59007_951_1_574 (ec59007_951_1_2906 p)

private theorem ec59007_951_1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) ec59007_951_1_67 ec59007_951_1_509 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2574 p ec59007_951_1_67 ec59007_951_1_302 ec59007_951_1_509 (ec59007_951_1_2898 p)

private theorem ec59007_951_1_2962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) ec59007_951_1_237 (ec59007_951_1_2566 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2692 p ec59007_951_1_237 (ec59007_951_1_1726 p) (ec59007_951_1_2566 p) (ec59007_951_1_2695 p)

private theorem ec59007_951_1_2967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_257 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2410 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84577878272)) (ec59007_951_1_2926 p)

private theorem ec59007_951_1_2974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2293 p) ec59007_951_1_21 ec59007_951_1_511 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2358 p ec59007_951_1_21 (ec59007_951_1_1547 p) ec59007_951_1_511 (ec59007_951_1_2921 p)

private theorem ec59007_951_1_3010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) ec59007_951_1_265 (ec59007_951_1_2704 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2755 p ec59007_951_1_265 (ec59007_951_1_1134 p) (ec59007_951_1_2704 p) (ec59007_951_1_2750 p)

private theorem ec59007_951_1_3012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1291068) ec59007_951_1_430 (ec59007_951_1_2392 p) ec59007_951_1_10 ec59007_951_1_574 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2458 p ec59007_951_1_10 (ec59007_951_1_1578 p) ec59007_951_1_574 (ec59007_951_1_2954 p)

private theorem ec59007_951_1_3015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) ec59007_951_1_265 (ec59007_951_1_2737 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2771 p ec59007_951_1_265 (ec59007_951_1_330 p) (ec59007_951_1_2737 p) (ec59007_951_1_2773 p)

private theorem ec59007_951_1_3017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1196957708) ec59007_951_1_422 (ec59007_951_1_2423 p) ec59007_951_1_21 ec59007_951_1_511 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2474 p ec59007_951_1_21 (ec59007_951_1_1694 p) ec59007_951_1_511 (ec59007_951_1_2955 p)

private theorem ec59007_951_1_3020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_224 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2570 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11309124202037256)) (ec59007_951_1_2961 p)

private theorem ec59007_951_1_3022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2212 p) (ec59007_951_1_2248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_2121 p) (ec59007_951_1_2095 p) (ec59007_951_1_2212 p) (ec59007_951_1_2248 p) (ec59007_951_1_2217 p) (ec59007_951_1_273 p (ec59007_951_1_1501 p) (ec59007_951_1_1551 p) (ec59007_951_1_1694 p) (ec59007_951_1_1726 p) (ec59007_951_1_1706 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_1726 p))) (ec59007_951_1_2096 p)

private theorem ec59007_951_1_3023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) ec59007_951_1_115 (ec59007_951_1_2525 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2783 p ec59007_951_1_115 (ec59007_951_1_2417 p) (ec59007_951_1_2525 p) (ec59007_951_1_2782 p)

private theorem ec59007_951_1_3026 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (Nat.add ec59007_951_1_641 ec59007_951_1_914) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) (ec59007_951_1_200 ec59007_951_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1289) (ec59007_951_1_1290 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1289 ec59007_951_1_641 ec59007_951_1_914 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1289 ec59007_951_1_417 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1289 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1289) (ec59007_951_1_1285 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec59007_951_1_2106) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1289 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_394 ec59007_951_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1289 ec59007_951_1_168 ec59007_951_1_214 (nat_lit 69) (ec59007_951_1_1290 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec59007_951_1_2106)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1289 ec59007_951_1_910 ec59007_951_1_423 (nat_lit 100) (ec59007_951_1_1285 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1))

private theorem ec59007_951_1_3033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) ec59007_951_1_109 (ec59007_951_1_2560 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2805 p ec59007_951_1_109 (ec59007_951_1_2489 p) (ec59007_951_1_2560 p) (ec59007_951_1_2806 p)

private theorem ec59007_951_1_3034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p)) (ec59007_951_1_2489 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_282 ec59007_951_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2801 p ec59007_951_1_109 (ec59007_951_1_2489 p) (ec59007_951_1_2560 p) (ec59007_951_1_2806 p)

private theorem ec59007_951_1_3046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_2335 p) (ec59007_951_1_2374 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_268 p (ec59007_951_1_2273 p) (ec59007_951_1_2252 p) (ec59007_951_1_2335 p) (ec59007_951_1_2374 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec59007_951_1_2335 p)) (ec59007_951_1_273 p (ec59007_951_1_2121 p) (ec59007_951_1_918 p) (ec59007_951_1_2212 p) (ec59007_951_1_1134 p) (ec59007_951_1_2217 p) (ec59007_951_1_1154 p)) (ec59007_951_1_2249 p)

private theorem ec59007_951_1_3051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) ec59007_951_1_149 (ec59007_951_1_2276 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2692 p ec59007_951_1_149 (ec59007_951_1_1694 p) (ec59007_951_1_2276 p) (ec59007_951_1_2962 p)

private theorem ec59007_951_1_3059 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (Nat.add ec59007_951_1_646 ec59007_951_1_876) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 (nat_lit 0) (ec59007_951_1_183 ec59007_951_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1523) (ec59007_951_1_1535 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1523 ec59007_951_1_646 ec59007_951_1_876 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1523 ec59007_951_1_429 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1523 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1523) (ec59007_951_1_1536 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_951_1_2344) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_951_1_168) ec59007_951_1_1158 ec59007_951_1_376 ec59007_951_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1523 ec59007_951_1_168 ec59007_951_1_217 (nat_lit 10000000000) (ec59007_951_1_1535 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_951_1_2344)) (ec59007_951_1_1536 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_951_1_1158 ec59007_951_1_168 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_951_1_1072)))

private theorem ec59007_951_1_3063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_1158) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_951_1_1158 (ec59007_951_1_104 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_951_1_3059

private theorem ec59007_951_1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_104 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 (ec59007_951_1_104 p) ec59007_951_1_3059 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_951_1_3067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_811 p).1 (ec59007_951_1_3064 p)

private theorem ec59007_951_1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_104 p) (ec59007_951_1_1 p) (ec59007_951_1_3064 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_1 p) (ec59007_951_1_104 p) (ec59007_951_1_184 p))

private theorem ec59007_951_1_3070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_748 p).1 (ec59007_951_1_3068 p)

private theorem ec59007_951_1_3076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_969 p) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_975 p) (ec59007_951_1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_1113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_975 p) (nat_lit 0) ec59007_951_1_433 (ec59007_951_1_1359 p) (ec59007_951_1_2186 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec59007_951_1_1817 p Bool.false Bool.false (ec59007_951_1_1499 p Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1342 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_242 p) (nat_lit 0) ec59007_951_1_210 (ec59007_951_1_1364 p) (ec59007_951_1_2481 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_984 p) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_922 p) (ec59007_951_1_984 p) (ec59007_951_1_747 p) (ec59007_951_1_1705 p)) (ec59007_951_1_1467 p)))) (ec59007_951_1_2842 p))) (ec59007_951_1_2009 p)) (ec59007_951_1_1925 p)

private theorem ec59007_951_1_3079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) ec59007_951_1_64 ec59007_951_1_602 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2783 p ec59007_951_1_64 (ec59007_951_1_2489 p) ec59007_951_1_602 (ec59007_951_1_3023 p)

private theorem ec59007_951_1_3080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) ec59007_951_1_129 (ec59007_951_1_2434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2755 p ec59007_951_1_129 (ec59007_951_1_2212 p) (ec59007_951_1_2434 p) (ec59007_951_1_3010 p)

private theorem ec59007_951_1_3100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) ec59007_951_1_129 (ec59007_951_1_2427 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2771 p ec59007_951_1_129 (ec59007_951_1_2417 p) (ec59007_951_1_2427 p) (ec59007_951_1_3015 p)

private theorem ec59007_951_1_3101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1051 p).1 (ec59007_951_1_2628 p) (ec59007_951_1_3070 p)

private theorem ec59007_951_1_3105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) ec59007_951_1_26 (ec59007_951_1_2539 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2805 p ec59007_951_1_26 ec59007_951_1_302 (ec59007_951_1_2539 p) (ec59007_951_1_3033 p)

private theorem ec59007_951_1_3107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1078 p).2.2.2.2.2.2.1 (ec59007_951_1_3101 p)

private theorem ec59007_951_1_3108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) ec59007_951_1_13 ec59007_951_1_488 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2692 p ec59007_951_1_13 (ec59007_951_1_2212 p) ec59007_951_1_488 (ec59007_951_1_3051 p)

private theorem ec59007_951_1_3114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1129 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1129 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1264 p).2.2.2.2.2.2.1 ((ec59007_951_1_1232 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_3101 p))

private theorem ec59007_951_1_3169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_361 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2698 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2514030604)) (ec59007_951_1_3108 p)

private theorem ec59007_951_1_3172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_402 ec59007_951_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2752 p ec59007_951_1_80 ec59007_951_1_168 (ec59007_951_1_2366 p) (ec59007_951_1_3080 p)

private theorem ec59007_951_1_3173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2738 p) ec59007_951_1_80 (ec59007_951_1_2366 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2755 p ec59007_951_1_80 ec59007_951_1_168 (ec59007_951_1_2366 p) (ec59007_951_1_3080 p)

private theorem ec59007_951_1_3176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1413640525254668) ec59007_951_1_402 (ec59007_951_1_2760 p) ec59007_951_1_80 ec59007_951_1_497 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2771 p ec59007_951_1_80 (ec59007_951_1_2335 p) ec59007_951_1_497 (ec59007_951_1_3100 p)

private theorem ec59007_951_1_3184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1254 p).1 ((ec59007_951_1_745 p).1 (ec59007_951_1_3068 p)) (ec59007_951_1_3070 p)

private theorem ec59007_951_1_3185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1281 p).2.2.2.2.2.2.1 (ec59007_951_1_3184 p)

private theorem ec59007_951_1_3187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1448 p).1 (ec59007_951_1_2628 p) (ec59007_951_1_3184 p)

private theorem ec59007_951_1_3188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1485 p).2.2.2.2.2.2.1 (ec59007_951_1_3187 p)

private theorem ec59007_951_1_3189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1667 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_3187 p)

private theorem ec59007_951_1_3190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1686 p).2.2.2.2.2.2.1 (ec59007_951_1_3189 p)

private theorem ec59007_951_1_3203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_243 p) (ec59007_951_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1181 (ec59007_951_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_90 ec59007_951_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (Nat.add ec59007_951_1_855 ec59007_951_1_1386) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_90 (nat_lit 0) (ec59007_951_1_326 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1179) (ec59007_951_1_1194 (nat_lit 1) ec59007_951_1_90 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec59007_951_1_2285) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_1202 ec59007_951_1_855 ec59007_951_1_1386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1179 ec59007_951_1_785 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1179 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_97 (nat_lit 0) ec59007_951_1_734 ec59007_951_1_1209 (ec59007_951_1_1183 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_3026 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_97 ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))) (ec59007_951_1_1202 ec59007_951_1_733 ec59007_951_1_1166 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1179 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (nat_lit 0) ec59007_951_1_547 ec59007_951_1_1209 (ec59007_951_1_1183 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (Nat.add ec59007_951_1_751 ec59007_951_1_868) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (nat_lit 0) (ec59007_951_1_177 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1009) (ec59007_951_1_1006 (nat_lit 1) ec59007_951_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec59007_951_1_1648) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1009 ec59007_951_1_751 ec59007_951_1_868 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1009 ec59007_951_1_508 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1009 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_92 (nat_lit 0) ec59007_951_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1009) (ec59007_951_1_988 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (Nat.add ec59007_951_1_637 ec59007_951_1_916) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_92 (nat_lit 0) (ec59007_951_1_209 ec59007_951_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1253) (ec59007_951_1_1245 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1253 ec59007_951_1_637 ec59007_951_1_916 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1253 ec59007_951_1_447 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1253 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) ec59007_951_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1253) (ec59007_951_1_1258 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec59007_951_1_2089) ec59007_951_1_3026)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1253 ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_452 ec59007_951_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1253 ec59007_951_1_910 ec59007_951_1_267 (nat_lit 594) (ec59007_951_1_1245 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec59007_951_1_2089)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1253 ec59007_951_1_92 ec59007_951_1_408 (nat_lit 256) (ec59007_951_1_1258 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247)) ec59007_951_1_649))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1009 ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_569 ec59007_951_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1009 ec59007_951_1_92 ec59007_951_1_459 (nat_lit 10) (ec59007_951_1_1006 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003)) (ec59007_951_1_988 (nat_lit 1) ec59007_951_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec59007_951_1_1648) ec59007_951_1_286))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1179 ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_1025 ec59007_951_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_951_1_1179 ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_787 ec59007_951_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1179 ec59007_951_1_97 ec59007_951_1_693 (nat_lit 10) (ec59007_951_1_1194 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190)) (ec59007_951_1_1194 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014)) (ec59007_951_1_1183 (nat_lit 1) ec59007_951_1_90 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec59007_951_1_2285) ec59007_951_1_647)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_1181 ec59007_951_1_90 ec59007_951_1_1687)) (ec59007_951_1_3063 p)) (ec59007_951_1_1062 p)

private theorem ec59007_951_1_3204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_691 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_3203 p)

private theorem ec59007_951_1_3210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add ec59007_951_1_1160 ec59007_951_1_1887) (Bool.or Bool.true Bool.true) :=
  ec59007_951_1_1460 ec59007_951_1_1160 ec59007_951_1_1887 Bool.true Bool.true (ec59007_951_1_1463 ec59007_951_1_1124 Bool.true (nat_lit 12799) (ec59007_951_1_1461 ec59007_951_1_327 ec59007_951_1_186 ec59007_951_1_738 ec59007_951_1_860 (ec59007_951_1_1721 (nat_lit 69) ec59007_951_1_2741) (ec59007_951_1_1464 ec59007_951_1_97 ec59007_951_1_824 (nat_lit 100) (ec59007_951_1_1453 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (Nat.add ec59007_951_1_998 ec59007_951_1_1052) ec59007_951_1_327 ec59007_951_1_186 (Nat.mul (nat_lit 69) ec59007_951_1_383) (Nat.mul (nat_lit 100) ec59007_951_1_722) (ec59007_951_1_1508 ec59007_951_1_168 ec59007_951_1_383 (nat_lit 69) (ec59007_951_1_1484 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_951_1_2615)) (ec59007_951_1_1498 ec59007_951_1_97 ec59007_951_1_722 (nat_lit 100) (ec59007_951_1_1490 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1469 ec59007_951_1_998 ec59007_951_1_1052 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1469 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_500 ec59007_951_1_702 (ec59007_951_1_1498 ec59007_951_1_168 ec59007_951_1_438 (nat_lit 69) (ec59007_951_1_1490 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_951_1_2615)) (ec59007_951_1_1508 ec59007_951_1_910 ec59007_951_1_595 (nat_lit 100) (ec59007_951_1_1484 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1469 ec59007_951_1_999 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1469 ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_555 ec59007_951_1_717 (ec59007_951_1_1490 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296) (ec59007_951_1_1484 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_951_1_1460 ec59007_951_1_1135 ec59007_951_1_1402 Bool.true Bool.false (ec59007_951_1_1463 ec59007_951_1_1092 Bool.true (nat_lit 99) (ec59007_951_1_1461 ec59007_951_1_318 ec59007_951_1_199 ec59007_951_1_701 ec59007_951_1_838 (ec59007_951_1_1721 (nat_lit 20493) ec59007_951_1_2741) (ec59007_951_1_1464 ec59007_951_1_94 ec59007_951_1_804 (nat_lit 1280) (ec59007_951_1_1453 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (Nat.add ec59007_951_1_1080 ec59007_951_1_1084) ec59007_951_1_318 ec59007_951_1_199 (Nat.mul (nat_lit 20493) ec59007_951_1_382) (Nat.mul (nat_lit 1280) ec59007_951_1_624) (ec59007_951_1_1235 ec59007_951_1_168 ec59007_951_1_382 (nat_lit 20493) (ec59007_951_1_1218 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_951_1_2337)) (ec59007_951_1_1228 ec59007_951_1_94 ec59007_951_1_624 (nat_lit 1280) (ec59007_951_1_1217 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1224 ec59007_951_1_1080 ec59007_951_1_1084 Bool.true Bool.false (ec59007_951_1_1227 ec59007_951_1_1027 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1224 ec59007_951_1_318 ec59007_951_1_196 ec59007_951_1_564 ec59007_951_1_777 (ec59007_951_1_1228 ec59007_951_1_168 ec59007_951_1_448 (nat_lit 20493) (ec59007_951_1_1217 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_951_1_2337)) (ec59007_951_1_1235 ec59007_951_1_92 ec59007_951_1_696 (nat_lit 12800) (ec59007_951_1_1218 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (Nat.add ec59007_951_1_1044 ec59007_951_1_1109) ec59007_951_1_318 ec59007_951_1_196 (Nat.mul (nat_lit 20493) ec59007_951_1_388) (Nat.mul (nat_lit 12800) ec59007_951_1_664) (ec59007_951_1_1502 ec59007_951_1_168 ec59007_951_1_388 (nat_lit 20493) (ec59007_951_1_1478 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_951_1_2618)) (ec59007_951_1_1505 ec59007_951_1_92 ec59007_951_1_664 (nat_lit 12800) (ec59007_951_1_1470 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1488 ec59007_951_1_1044 ec59007_951_1_1109 Bool.true Bool.false (ec59007_951_1_1504 ec59007_951_1_997 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1488 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_613 ec59007_951_1_690 (ec59007_951_1_1505 ec59007_951_1_168 ec59007_951_1_462 (nat_lit 69) (ec59007_951_1_1470 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_951_1_2618)) (ec59007_951_1_1502 ec59007_951_1_910 ec59007_951_1_622 (nat_lit 100) (ec59007_951_1_1478 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_951_1_1504 ec59007_951_1_1056 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1488 ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_713 ec59007_951_1_794 (ec59007_951_1_1505 ec59007_951_1_910 ec59007_951_1_522 (nat_lit 594) (ec59007_951_1_1470 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295)) (ec59007_951_1_1502 ec59007_951_1_92 ec59007_951_1_698 (nat_lit 256) (ec59007_951_1_1478 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471)) ec59007_951_1_649)))))) (ec59007_951_1_1227 ec59007_951_1_1021 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1224 ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_776 ec59007_951_1_607 (ec59007_951_1_1228 ec59007_951_1_92 ec59007_951_1_725 (nat_lit 10) (ec59007_951_1_1217 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220)) (ec59007_951_1_1218 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051) ec59007_951_1_286)))))) (ec59007_951_1_1463 ec59007_951_1_1358 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1442 ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_1149 ec59007_951_1_679 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_951_1_1442 ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_883 ec59007_951_1_763 (ec59007_951_1_1465 ec59007_951_1_97 ec59007_951_1_833 (nat_lit 10) (ec59007_951_1_1446 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456)) (ec59007_951_1_1446 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268)) (ec59007_951_1_1453 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580) ec59007_951_1_647)))

private theorem ec59007_951_1_3234 :
    @LT.lt Real Real.instLT ec59007_951_1_290 ec59007_951_1_195 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (Nat.add ec59007_951_1_1160 ec59007_951_1_1887) ec59007_951_1_290 ec59007_951_1_195 (Nat.mul (nat_lit 5865) ec59007_951_1_505) (Nat.mul (nat_lit 256) ec59007_951_1_681) (ec59007_951_1_1464 ec59007_951_1_168 ec59007_951_1_505 (nat_lit 5865) (ec59007_951_1_1453 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_951_1_2678)) (ec59007_951_1_1465 ec59007_951_1_90 ec59007_951_1_681 (nat_lit 256) (ec59007_951_1_1446 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580)) (nat_lit 499) ((by decide +kernel)) ec59007_951_1_3210

private theorem ec59007_951_1_3250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_502 ec59007_951_1_737) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1745 ec59007_951_1_290 ec59007_951_1_195 ec59007_951_1_502 ec59007_951_1_737 (ec59007_951_1_1760 ec59007_951_1_168 ec59007_951_1_374 (nat_lit 5865) (ec59007_951_1_1742 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_951_1_2672)) (ec59007_951_1_1757 ec59007_951_1_90 ec59007_951_1_516 (nat_lit 256) (ec59007_951_1_1743 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523)) ec59007_951_1_3234

private theorem ec59007_951_1_3251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 ec59007_951_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1745 ec59007_951_1_983 ec59007_951_1_1049 Bool.true Bool.false ec59007_951_1_3250

private theorem ec59007_951_1_3266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  ec59007_951_1_3251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1745 ec59007_951_1_994 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1745 ec59007_951_1_90 ec59007_951_1_1181 ec59007_951_1_515 ec59007_951_1_715 (ec59007_951_1_1742 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523) (ec59007_951_1_1743 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741) ec59007_951_1_1687))

private theorem ec59007_951_1_3273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) (Nat.add ec59007_951_1_871 ec59007_951_1_1324) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2479 p ec59007_951_1_871 ec59007_951_1_1324 Bool.true Bool.false (ec59007_951_1_2480 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_854 p) (nat_lit 0) ec59007_951_1_823 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2477 p)) (ec59007_951_1_2476 p ec59007_951_1_261 (ec59007_951_1_854 p) (ec59007_951_1_2275 p) (ec59007_951_1_2475 p)) (ec59007_951_1_3204 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2477 p) (ec59007_951_1_1804 p) (ec59007_951_1_1694 p) ec59007_951_1_1123 ec59007_951_1_742 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2477 p) (ec59007_951_1_1547 p) (ec59007_951_1_854 p) ec59007_951_1_769 ec59007_951_1_845 (ec59007_951_1_2478 p ec59007_951_1_123 (ec59007_951_1_1547 p) (ec59007_951_1_1879 p) (ec59007_951_1_2864 p)) (ec59007_951_1_2478 p ec59007_951_1_261 (ec59007_951_1_854 p) (ec59007_951_1_2275 p) (ec59007_951_1_2475 p))) (ec59007_951_1_2476 p ec59007_951_1_21 (ec59007_951_1_1694 p) ec59007_951_1_511 (ec59007_951_1_2955 p)) (ec59007_951_1_2875 p))

private theorem ec59007_951_1_3279 :
    @LT.lt Real Real.instLT ec59007_951_1_290 ec59007_951_1_1219 :=
  ec59007_951_1_463 ec59007_951_1_1624 ec59007_951_1_1431 ec59007_951_1_290 ec59007_951_1_1219 ec59007_951_1_606 ec59007_951_1_810 (ec59007_951_1_1757 ec59007_951_1_168 ec59007_951_1_405 (nat_lit 5865) (ec59007_951_1_1743 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_951_1_2672)) (ec59007_951_1_1760 ec59007_951_1_1181 ec59007_951_1_699 (nat_lit 256) (ec59007_951_1_1742 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741)) (nat_lit 0) ((by decide +kernel)) ec59007_951_1_3266

private theorem ec59007_951_1_3294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_502 ec59007_951_1_784) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1780 p) ec59007_951_1_290 ec59007_951_1_1219 ec59007_951_1_502 ec59007_951_1_784 (ec59007_951_1_1790 p ec59007_951_1_168 ec59007_951_1_374 (nat_lit 5865) (ec59007_951_1_1783 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2687 p))) (ec59007_951_1_1789 p ec59007_951_1_1181 ec59007_951_1_715 (nat_lit 256) (ec59007_951_1_1771 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p))) ec59007_951_1_3279

private theorem ec59007_951_1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) ec59007_951_1_1054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1780 p) ec59007_951_1_1038 ec59007_951_1_1054 Bool.true Bool.false (ec59007_951_1_3294 p)

private theorem ec59007_951_1_3334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3299 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1780 p) ec59007_951_1_1008 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1780 p) ec59007_951_1_1181 (ec59007_951_1_243 p) ec59007_951_1_699 ec59007_951_1_516 (ec59007_951_1_1783 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p)) (ec59007_951_1_1771 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p)) (ec59007_951_1_3063 p)))

private theorem ec59007_951_1_3351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_290 (ec59007_951_1_381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_463 (ec59007_951_1_1669 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) ec59007_951_1_290 (ec59007_951_1_381 p) ec59007_951_1_606 (Nat.mul (nat_lit 256) ec59007_951_1_515) (ec59007_951_1_1789 p ec59007_951_1_168 ec59007_951_1_405 (nat_lit 5865) (ec59007_951_1_1771 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2687 p))) (ec59007_951_1_1790 p (ec59007_951_1_243 p) ec59007_951_1_515 (nat_lit 256) (ec59007_951_1_1783 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3334 p)

private theorem ec59007_951_1_3363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1272 p) (Nat.add ec59007_951_1_502 ec59007_951_1_737) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1272 p) ec59007_951_1_290 (ec59007_951_1_381 p) ec59007_951_1_502 ec59007_951_1_737 (ec59007_951_1_1305 p ec59007_951_1_168 ec59007_951_1_374 (nat_lit 5865) (ec59007_951_1_1280 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2448 p))) (ec59007_951_1_1308 p (ec59007_951_1_243 p) ec59007_951_1_516 (nat_lit 256) (ec59007_951_1_1268 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2099 p))) (ec59007_951_1_3351 p)

private theorem ec59007_951_1_3367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1272 p) ec59007_951_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1272 p) (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1272 p) ec59007_951_1_983 ec59007_951_1_1049 Bool.true Bool.false (ec59007_951_1_3363 p)

private theorem ec59007_951_1_3372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_616 ec59007_951_1_778) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1604 p) ec59007_951_1_290 (ec59007_951_1_381 p) ec59007_951_1_616 ec59007_951_1_778 (ec59007_951_1_1613 p ec59007_951_1_168 ec59007_951_1_451 (nat_lit 5865) (ec59007_951_1_1600 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_951_1_2657 p))) (ec59007_951_1_1614 p (ec59007_951_1_243 p) ec59007_951_1_714 (nat_lit 256) (ec59007_951_1_1588 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p))) (ec59007_951_1_3351 p)

private theorem ec59007_951_1_3373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_951_1_1028) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1617 p ec59007_951_1_1028 Bool.true (nat_lit 299) (ec59007_951_1_3372 p)

private theorem ec59007_951_1_3381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) ec59007_951_1_1079 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1604 p) ec59007_951_1_1082 ec59007_951_1_1079 Bool.true Bool.false (ec59007_951_1_3373 p)

private theorem ec59007_951_1_3382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1272 p) (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3367 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1272 p) ec59007_951_1_994 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1272 p) (ec59007_951_1_243 p) (ec59007_951_1_102 p) ec59007_951_1_515 ec59007_951_1_715 (ec59007_951_1_1280 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2099 p)) (ec59007_951_1_1268 p ec59007_951_1_134 (ec59007_951_1_102 p) (ec59007_951_1_949 p) (ec59007_951_1_1282 p)) (ec59007_951_1_816 p)))

private theorem ec59007_951_1_3389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3381 p (ec59007_951_1_1617 p ec59007_951_1_1043 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1604 p) (ec59007_951_1_455 p) (ec59007_951_1_971 p) ec59007_951_1_765 ec59007_951_1_529 (ec59007_951_1_1613 p (ec59007_951_1_243 p) ec59007_951_1_732 (nat_lit 300) (ec59007_951_1_1600 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p))) (ec59007_951_1_1588 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p)) (ec59007_951_1_818 p)))

private theorem ec59007_951_1_3390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_290 (ec59007_951_1_231 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_463 (ec59007_951_1_1150 p) ec59007_951_1_1431 ec59007_951_1_290 (ec59007_951_1_231 p) ec59007_951_1_606 ec59007_951_1_810 (ec59007_951_1_1308 p ec59007_951_1_168 ec59007_951_1_405 (nat_lit 5865) (ec59007_951_1_1268 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2448 p))) (ec59007_951_1_1305 p (ec59007_951_1_102 p) ec59007_951_1_699 (nat_lit 256) (ec59007_951_1_1280 p ec59007_951_1_134 (ec59007_951_1_102 p) (ec59007_951_1_949 p) (ec59007_951_1_1282 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3382 p)

private theorem ec59007_951_1_3411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1526 p) (Nat.add ec59007_951_1_703 ec59007_951_1_806) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1526 p) ec59007_951_1_290 (ec59007_951_1_231 p) ec59007_951_1_703 ec59007_951_1_806 (ec59007_951_1_1545 p ec59007_951_1_168 ec59007_951_1_527 (nat_lit 5865) (ec59007_951_1_1517 p ec59007_951_1_9 ec59007_951_1_168 (ec59007_951_1_1022 p) (ec59007_951_1_2336 p))) (ec59007_951_1_1546 p (ec59007_951_1_102 p) ec59007_951_1_712 (nat_lit 256) (ec59007_951_1_1527 p ec59007_951_1_112 (ec59007_951_1_102 p) (ec59007_951_1_1182 p) (ec59007_951_1_1542 p))) (ec59007_951_1_3390 p)

private theorem ec59007_951_1_3412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1516 p) (Nat.add ec59007_951_1_578 ec59007_951_1_768) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1516 p) ec59007_951_1_290 (ec59007_951_1_231 p) ec59007_951_1_578 ec59007_951_1_768 (ec59007_951_1_1550 p ec59007_951_1_168 ec59007_951_1_419 (nat_lit 5865) (ec59007_951_1_1511 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 490704)) (ec59007_951_1_2631 p))) (ec59007_951_1_1552 p (ec59007_951_1_102 p) ec59007_951_1_689 (nat_lit 256) (ec59007_951_1_1515 p ec59007_951_1_137 (ec59007_951_1_102 p) (ec59007_951_1_1185 p) (ec59007_951_1_1520 p))) (ec59007_951_1_3390 p)

private theorem ec59007_951_1_3413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1526 p) (Nat.mul (Nat.succ (nat_lit 199)) ec59007_951_1_1059) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1549 p ec59007_951_1_1059 Bool.true (nat_lit 199) (ec59007_951_1_3411 p)

private theorem ec59007_951_1_3414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1516 p) (Nat.mul (Nat.succ (nat_lit 19)) ec59007_951_1_1032) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1548 p ec59007_951_1_1032 Bool.true (nat_lit 19) (ec59007_951_1_3412 p)

private theorem ec59007_951_1_3415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1526 p) ec59007_951_1_1046 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1526 p) (Nat.add ec59007_951_1_1110 ec59007_951_1_1046) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1526 p) ec59007_951_1_1110 ec59007_951_1_1046 Bool.true Bool.false (ec59007_951_1_3413 p)

private theorem ec59007_951_1_3416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_332 (ec59007_951_1_1013 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) ec59007_951_1_332 (ec59007_951_1_1013 p) (Nat.mul (nat_lit 439875) ec59007_951_1_428) (Nat.mul (nat_lit 64) ec59007_951_1_498) (ec59007_951_1_1614 p ec59007_951_1_168 ec59007_951_1_428 (nat_lit 439875) (ec59007_951_1_1588 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_951_1_2657 p))) (ec59007_951_1_1613 p (ec59007_951_1_971 p) ec59007_951_1_498 (nat_lit 64) (ec59007_951_1_1600 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_951_1_3389 p)

private theorem ec59007_951_1_3417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1516 p) ec59007_951_1_1081 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1516 p) (Nat.add ec59007_951_1_1083 ec59007_951_1_1081) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1516 p) ec59007_951_1_1083 ec59007_951_1_1081 Bool.true Bool.false (ec59007_951_1_3414 p)

private theorem ec59007_951_1_3430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1516 p) (Nat.add ec59007_951_1_1083 ec59007_951_1_1081) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3417 p (ec59007_951_1_1548 p ec59007_951_1_1031 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1516 p) (ec59007_951_1_255 p) (ec59007_951_1_927 p) ec59007_951_1_803 ec59007_951_1_506 (ec59007_951_1_1550 p (ec59007_951_1_102 p) ec59007_951_1_662 (nat_lit 20) (ec59007_951_1_1511 p ec59007_951_1_137 (ec59007_951_1_102 p) (ec59007_951_1_1185 p) (ec59007_951_1_1520 p))) (ec59007_951_1_1515 p ec59007_951_1_20 (ec59007_951_1_927 p) ec59007_951_1_513 (ec59007_951_1_2332 p)) (ec59007_951_1_757 p)))

private theorem ec59007_951_1_3432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1526 p) (Nat.add ec59007_951_1_1110 ec59007_951_1_1046) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3415 p (ec59007_951_1_1549 p ec59007_951_1_1002 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1526 p) (ec59007_951_1_225 p) (ec59007_951_1_926 p) ec59007_951_1_766 ec59007_951_1_420 (ec59007_951_1_1545 p (ec59007_951_1_102 p) ec59007_951_1_720 (nat_lit 200) (ec59007_951_1_1517 p ec59007_951_1_112 (ec59007_951_1_102 p) (ec59007_951_1_1182 p) (ec59007_951_1_1542 p))) (ec59007_951_1_1527 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824)) (ec59007_951_1_2630 p)) (ec59007_951_1_758 p)))

private theorem ec59007_951_1_3450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) (Nat.add ec59007_951_1_627 ec59007_951_1_678) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1803 p ec59007_951_1_332 (ec59007_951_1_1013 p) ec59007_951_1_627 ec59007_951_1_678 (ec59007_951_1_1797 p ec59007_951_1_168 ec59007_951_1_368 (nat_lit 439875) (ec59007_951_1_1791 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec59007_951_1_2715 p))) (ec59007_951_1_1800 p (ec59007_951_1_971 p) ec59007_951_1_597 (nat_lit 64) (ec59007_951_1_1788 p ec59007_951_1_57 (ec59007_951_1_971 p) ec59007_951_1_490 (ec59007_951_1_2554 p))) (ec59007_951_1_3416 p)

private theorem ec59007_951_1_3454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_951_1_990) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1807 p ec59007_951_1_990 Bool.true (nat_lit 65535) (ec59007_951_1_3450 p)

private theorem ec59007_951_1_3458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) ec59007_951_1_1256 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) (Nat.add ec59007_951_1_1053 ec59007_951_1_1256) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1787 p) ec59007_951_1_1053 ec59007_951_1_1256 Bool.true Bool.true (ec59007_951_1_3454 p)

private theorem ec59007_951_1_3463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_355 (ec59007_951_1_970 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 490704) ec59007_951_1_223 (ec59007_951_1_1370 p) (Nat.add ec59007_951_1_1083 ec59007_951_1_1081) ec59007_951_1_355 (ec59007_951_1_970 p) (Nat.mul (nat_lit 29325) ec59007_951_1_380) (Nat.mul (nat_lit 64) ec59007_951_1_619) (ec59007_951_1_1552 p ec59007_951_1_168 ec59007_951_1_380 (nat_lit 29325) (ec59007_951_1_1515 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 490704)) (ec59007_951_1_2631 p))) (ec59007_951_1_1550 p (ec59007_951_1_927 p) ec59007_951_1_619 (nat_lit 64) (ec59007_951_1_1511 p ec59007_951_1_20 (ec59007_951_1_927 p) ec59007_951_1_513 (ec59007_951_1_2332 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_951_1_3430 p)

private theorem ec59007_951_1_3464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_349 (ec59007_951_1_977 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 4897824) ec59007_951_1_218 (ec59007_951_1_1369 p) (Nat.add ec59007_951_1_1110 ec59007_951_1_1046) ec59007_951_1_349 (ec59007_951_1_977 p) (Nat.mul (nat_lit 146625) ec59007_951_1_626) (Nat.mul (nat_lit 32) ec59007_951_1_379) (ec59007_951_1_1546 p ec59007_951_1_168 ec59007_951_1_626 (nat_lit 146625) (ec59007_951_1_1527 p ec59007_951_1_9 ec59007_951_1_168 (ec59007_951_1_1022 p) (ec59007_951_1_2336 p))) (ec59007_951_1_1545 p (ec59007_951_1_926 p) ec59007_951_1_379 (nat_lit 32) (ec59007_951_1_1517 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824)) (ec59007_951_1_2630 p))) (nat_lit 7) ((by decide +kernel)) (ec59007_951_1_3432 p)

private theorem ec59007_951_1_3492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1787 p) (Nat.add ec59007_951_1_1053 ec59007_951_1_1256) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3458 p (ec59007_951_1_1807 p ec59007_951_1_1201 Bool.true (nat_lit 63) (ec59007_951_1_1803 p (ec59007_951_1_1017 p) (ec59007_951_1_1098 p) ec59007_951_1_656 ec59007_951_1_989 (ec59007_951_1_1797 p (ec59007_951_1_971 p) ec59007_951_1_576 (nat_lit 65536) (ec59007_951_1_1791 p ec59007_951_1_57 (ec59007_951_1_971 p) ec59007_951_1_490 (ec59007_951_1_2554 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_1787 p) (ec59007_951_1_922 p) ec59007_951_1_284 ec59007_951_1_707 ec59007_951_1_592 (ec59007_951_1_1788 p ec59007_951_1_141 (ec59007_951_1_922 p) (ec59007_951_1_1223 p) (ec59007_951_1_1793 p)) (ec59007_951_1_1941 p (nat_lit 1048576) (ec59007_951_1_2795 p))) (ec59007_951_1_1198 p)))

private theorem ec59007_951_1_3494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add ec59007_951_1_802 ec59007_951_1_885) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2201 p ec59007_951_1_355 (ec59007_951_1_970 p) ec59007_951_1_802 ec59007_951_1_885 (ec59007_951_1_2279 p (nat_lit 29325) (ec59007_951_1_2924 p)) (ec59007_951_1_2207 p (ec59007_951_1_927 p) ec59007_951_1_847 (nat_lit 64) (ec59007_951_1_2195 p ec59007_951_1_238 (ec59007_951_1_927 p) (ec59007_951_1_1940 p) (ec59007_951_1_2198 p))) (ec59007_951_1_3463 p)

private theorem ec59007_951_1_3496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) (Nat.add ec59007_951_1_729 ec59007_951_1_789) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2039 p) ec59007_951_1_349 (ec59007_951_1_977 p) ec59007_951_1_729 ec59007_951_1_789 (ec59007_951_1_2045 p ec59007_951_1_168 ec59007_951_1_549 (nat_lit 146625) (ec59007_951_1_2043 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 586884)) (ec59007_951_1_2878 p))) (ec59007_951_1_2049 p (ec59007_951_1_926 p) ec59007_951_1_682 (nat_lit 32) (ec59007_951_1_2040 p ec59007_951_1_71 (ec59007_951_1_926 p) ec59007_951_1_539 (ec59007_951_1_2820 p))) (ec59007_951_1_3464 p)

private theorem ec59007_951_1_3498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.mul (Nat.succ (nat_lit 31)) ec59007_951_1_1143) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2209 p ec59007_951_1_1143 Bool.true (nat_lit 31) (ec59007_951_1_3494 p)

private theorem ec59007_951_1_3503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) ec59007_951_1_1367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) (Nat.add ec59007_951_1_1055 ec59007_951_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2044 p ec59007_951_1_1055 ec59007_951_1_1367 Bool.true Bool.false (ec59007_951_1_3496 p)

private theorem ec59007_951_1_3504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) ec59007_951_1_1826 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add ec59007_951_1_1186 ec59007_951_1_1826) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2203 p ec59007_951_1_1186 ec59007_951_1_1826 Bool.true Bool.true (ec59007_951_1_3498 p)

private theorem ec59007_951_1_3510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_333 (ec59007_951_1_922 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 115327369472) ec59007_951_1_220 (ec59007_951_1_1670 p) (Nat.add ec59007_951_1_1053 ec59007_951_1_1256) ec59007_951_1_333 (ec59007_951_1_922 p) (Nat.mul (nat_lit 449383424) ec59007_951_1_358) (ec59007_951_1_308 ec59007_951_1_141) (ec59007_951_1_1941 p (nat_lit 449383424) (ec59007_951_1_2795 p)) (ec59007_951_1_1791 p ec59007_951_1_141 (ec59007_951_1_922 p) (ec59007_951_1_1223 p) (ec59007_951_1_1793 p)) (nat_lit 63) ((by decide +kernel)) (ec59007_951_1_3492 p)

private theorem ec59007_951_1_3511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add ec59007_951_1_800 ec59007_951_1_719) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2201 p ec59007_951_1_349 (ec59007_951_1_977 p) ec59007_951_1_800 ec59007_951_1_719 (ec59007_951_1_2279 p (nat_lit 146625) (ec59007_951_1_2924 p)) (ec59007_951_1_2207 p (ec59007_951_1_926 p) ec59007_951_1_628 (nat_lit 32) (ec59007_951_1_2195 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41314176)) (ec59007_951_1_2923 p))) (ec59007_951_1_3464 p)

private theorem ec59007_951_1_3512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_922 p) (ec59007_951_1_984 p) → @LT.lt Real Real.instLT ec59007_951_1_333 (ec59007_951_1_984 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_366 (ec59007_951_1_922 p) (ec59007_951_1_984 p) (ec59007_951_1_3510 p)

private theorem ec59007_951_1_3513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_333 (ec59007_951_1_984 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3512 p (ec59007_951_1_1705 p)

private theorem ec59007_951_1_3514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → @LT.lt Real Real.instLT ec59007_951_1_333 (ec59007_951_1_242 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_366 (ec59007_951_1_984 p) (ec59007_951_1_242 p) (ec59007_951_1_3513 p)

private theorem ec59007_951_1_3515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.mul (Nat.succ (nat_lit 63)) ec59007_951_1_1071) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2209 p ec59007_951_1_1071 Bool.true (nat_lit 63) (ec59007_951_1_3511 p)

private theorem ec59007_951_1_3519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_333 (ec59007_951_1_242 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3514 p (ec59007_951_1_1467 p)

private theorem ec59007_951_1_3520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) ec59007_951_1_1344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add ec59007_951_1_1111 ec59007_951_1_1344) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2203 p ec59007_951_1_1111 ec59007_951_1_1344 Bool.true Bool.false (ec59007_951_1_3515 p)

private theorem ec59007_951_1_3525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1601 p) (Nat.add ec59007_951_1_528 ec59007_951_1_563) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1601 p) ec59007_951_1_333 (ec59007_951_1_242 p) ec59007_951_1_528 ec59007_951_1_563 (ec59007_951_1_1618 p ec59007_951_1_168 ec59007_951_1_432 (nat_lit 449383424) (ec59007_951_1_1594 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10785202204)) (ec59007_951_1_2632 p))) (ec59007_951_1_1586 p ec59007_951_1_43 (ec59007_951_1_242 p) ec59007_951_1_565 (ec59007_951_1_2397 p)) (ec59007_951_1_3519 p)

private theorem ec59007_951_1_3533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1601 p) (Nat.mul (Nat.succ (nat_lit 5)) ec59007_951_1_935) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1601 p) ec59007_951_1_935 Bool.true (nat_lit 5) (ec59007_951_1_3525 p)

private theorem ec59007_951_1_3538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1601 p) ec59007_951_1_1042 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1601 p) (Nat.add ec59007_951_1_1015 ec59007_951_1_1042) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1601 p) ec59007_951_1_1015 ec59007_951_1_1042 Bool.true Bool.false (ec59007_951_1_3533 p)

private theorem ec59007_951_1_3539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1601 p) (Nat.add ec59007_951_1_1015 ec59007_951_1_1042) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3538 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1601 p) (ec59007_951_1_431 p) (ec59007_951_1_975 p) ec59007_951_1_668 ec59007_951_1_657 (ec59007_951_1_1618 p (ec59007_951_1_242 p) ec59007_951_1_537 (nat_lit 6) (ec59007_951_1_1594 p ec59007_951_1_43 (ec59007_951_1_242 p) ec59007_951_1_565 (ec59007_951_1_2397 p))) (ec59007_951_1_1586 p ec59007_951_1_162 (ec59007_951_1_975 p) (ec59007_951_1_943 p) (ec59007_951_1_1608 p)) (ec59007_951_1_817 p))

private theorem ec59007_951_1_3561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_319 (ec59007_951_1_975 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 10785202204) ec59007_951_1_252 (ec59007_951_1_1429 p) (Nat.add ec59007_951_1_1015 ec59007_951_1_1042) ec59007_951_1_319 (ec59007_951_1_975 p) (Nat.mul (nat_lit 2696300544) ec59007_951_1_439) (ec59007_951_1_328 ec59007_951_1_162) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1601 p) ec59007_951_1_168 ec59007_951_1_439 (nat_lit 2696300544) (ec59007_951_1_1586 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10785202204)) (ec59007_951_1_2632 p))) (ec59007_951_1_1594 p ec59007_951_1_162 (ec59007_951_1_975 p) (ec59007_951_1_943 p) (ec59007_951_1_1608 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3539 p)

private theorem ec59007_951_1_3562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_975 p) (ec59007_951_1_969 p) → @LT.lt Real Real.instLT ec59007_951_1_319 (ec59007_951_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_356 (ec59007_951_1_975 p) (ec59007_951_1_969 p) (ec59007_951_1_3561 p)

private theorem ec59007_951_1_3563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_319 (ec59007_951_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3562 p (ec59007_951_1_2009 p)

private theorem ec59007_951_1_3566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_969 p) (ec59007_951_1_351 p) → @LT.lt Real Real.instLT ec59007_951_1_319 (ec59007_951_1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_356 (ec59007_951_1_969 p) (ec59007_951_1_351 p) (ec59007_951_1_3563 p)

private theorem ec59007_951_1_3567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_319 (ec59007_951_1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3566 p (ec59007_951_1_1925 p)

private theorem ec59007_951_1_3582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) (Nat.add ec59007_951_1_1055 ec59007_951_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3503 p (ec59007_951_1_2050 p ec59007_951_1_1330 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2039 p) (ec59007_951_1_1096 p) (ec59007_951_1_1145 p) ec59007_951_1_1058 ec59007_951_1_829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2039 p) (ec59007_951_1_351 p) (ec59007_951_1_926 p) ec59007_951_1_793 ec59007_951_1_686 (ec59007_951_1_2043 p ec59007_951_1_116 (ec59007_951_1_351 p) (ec59007_951_1_1187 p) (ec59007_951_1_2683 p)) (ec59007_951_1_2043 p ec59007_951_1_71 (ec59007_951_1_926 p) ec59007_951_1_539 (ec59007_951_1_2820 p))) (ec59007_951_1_2040 p ec59007_951_1_213 (ec59007_951_1_1145 p) (ec59007_951_1_1406 p) (ec59007_951_1_2038 p)) (ec59007_951_1_3107 p)))

private theorem ec59007_951_1_3589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) (Nat.add ec59007_951_1_718 ec59007_951_1_653) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1818 p) ec59007_951_1_319 (ec59007_951_1_351 p) ec59007_951_1_718 ec59007_951_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1818 p) ec59007_951_1_168 ec59007_951_1_608 (nat_lit 2696300544) (ec59007_951_1_1821 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10785202188)) (ec59007_951_1_2813 p))) (ec59007_951_1_1820 p ec59007_951_1_74 (ec59007_951_1_351 p) ec59007_951_1_550 (ec59007_951_1_2730 p)) (ec59007_951_1_3567 p)

private theorem ec59007_951_1_3590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) ec59007_951_1_1331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) (Nat.add ec59007_951_1_1039 ec59007_951_1_1331) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1831 p ec59007_951_1_1039 ec59007_951_1_1331 Bool.true Bool.false (ec59007_951_1_3589 p)

private theorem ec59007_951_1_3636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) (Nat.add ec59007_951_1_1039 ec59007_951_1_1331) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3590 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1818 p) (ec59007_951_1_842 p) (ec59007_951_1_904 p) ec59007_951_1_1095 ec59007_951_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_1818 p) (ec59007_951_1_330 p) (ec59007_951_1_351 p) ec59007_951_1_837 ec59007_951_1_704 (ec59007_951_1_1821 p ec59007_951_1_266 (ec59007_951_1_330 p) (ec59007_951_1_1397 p) (ec59007_951_1_1814 p)) (ec59007_951_1_1821 p ec59007_951_1_74 (ec59007_951_1_351 p) ec59007_951_1_550 (ec59007_951_1_2730 p))) (ec59007_951_1_1820 p ec59007_951_1_145 (ec59007_951_1_904 p) (ec59007_951_1_976 p) (ec59007_951_1_2558 p)) (ec59007_951_1_2726 p))

private theorem ec59007_951_1_3653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2039 p) (Nat.add ec59007_951_1_893 ec59007_951_1_1815) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2044 p ec59007_951_1_893 ec59007_951_1_1815 Bool.false Bool.true (ec59007_951_1_2050 p ec59007_951_1_841 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2039 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_351 p) (nat_lit 0) ec59007_951_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2039 p)) (ec59007_951_1_2040 p ec59007_951_1_116 (ec59007_951_1_351 p) (ec59007_951_1_1187 p) (ec59007_951_1_2683 p)) (ec59007_951_1_3076 p))) (ec59007_951_1_3582 p)

private theorem ec59007_951_1_3654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add ec59007_951_1_1111 ec59007_951_1_1344) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3520 p (ec59007_951_1_2209 p ec59007_951_1_1307 Bool.false (nat_lit 2047) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2188 p) (ec59007_951_1_1302 p) (ec59007_951_1_1352 p) ec59007_951_1_1066 ec59007_951_1_807 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2188 p) (ec59007_951_1_927 p) (ec59007_951_1_926 p) ec59007_951_1_846 ec59007_951_1_620 (ec59007_951_1_2190 p ec59007_951_1_238 (ec59007_951_1_927 p) (ec59007_951_1_1940 p) (ec59007_951_1_2198 p)) (ec59007_951_1_2190 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41314176)) (ec59007_951_1_2923 p))) (ec59007_951_1_2195 p ec59007_951_1_147 (ec59007_951_1_1352 p) (ec59007_951_1_1188 p) (ec59007_951_1_2767 p)) (ec59007_951_1_3185 p)))

private theorem ec59007_951_1_3657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1818 p) (Nat.add ec59007_951_1_861 ec59007_951_1_1756) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1831 p ec59007_951_1_861 ec59007_951_1_1756 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1818 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_330 p) (nat_lit 0) ec59007_951_1_827 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1818 p)) (ec59007_951_1_1820 p ec59007_951_1_266 (ec59007_951_1_330 p) (ec59007_951_1_1397 p) (ec59007_951_1_1814 p)) (ec59007_951_1_2060 p)) (ec59007_951_1_3636 p)

private theorem ec59007_951_1_3685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_319 (ec59007_951_1_904 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 10785202188) ec59007_951_1_449 (ec59007_951_1_1675 p) (Nat.add ec59007_951_1_861 ec59007_951_1_1756) ec59007_951_1_319 (ec59007_951_1_904 p) (Nat.mul (nat_lit 2696300544) ec59007_951_1_544) (ec59007_951_1_486 ec59007_951_1_145) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1818 p) ec59007_951_1_168 ec59007_951_1_544 (nat_lit 2696300544) (ec59007_951_1_1820 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10785202188)) (ec59007_951_1_2813 p))) (ec59007_951_1_1821 p ec59007_951_1_145 (ec59007_951_1_904 p) (ec59007_951_1_976 p) (ec59007_951_1_2558 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3657 p)

private theorem ec59007_951_1_3686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_349 (ec59007_951_1_1175 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_577 (ec59007_951_1_1975 p) (Nat.add ec59007_951_1_893 ec59007_951_1_1815) ec59007_951_1_349 (ec59007_951_1_1175 p) ec59007_951_1_661 (Nat.mul (nat_lit 32) ec59007_951_1_851) (ec59007_951_1_2049 p ec59007_951_1_168 ec59007_951_1_571 (nat_lit 146625) (ec59007_951_1_2040 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 586884)) (ec59007_951_1_2878 p))) (ec59007_951_1_2045 p (ec59007_951_1_1145 p) ec59007_951_1_851 (nat_lit 32) (ec59007_951_1_2043 p ec59007_951_1_213 (ec59007_951_1_1145 p) (ec59007_951_1_1406 p) (ec59007_951_1_2038 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3653 p)

private theorem ec59007_951_1_3712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1713 p) (Nat.add ec59007_951_1_524 ec59007_951_1_726) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1725 p ec59007_951_1_319 (ec59007_951_1_904 p) ec59007_951_1_524 ec59007_951_1_726 (ec59007_951_1_1719 p ec59007_951_1_168 ec59007_951_1_360 (nat_lit 2696300544) (ec59007_951_1_1711 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 706819010068484)) (ec59007_951_1_2681 p))) (ec59007_951_1_1716 p ec59007_951_1_158 (ec59007_951_1_904 p) (ec59007_951_1_1142 p) (ec59007_951_1_1710 p)) (ec59007_951_1_3685 p)

private theorem ec59007_951_1_3714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1713 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_951_1_995) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1713 p) ec59007_951_1_995 Bool.true (nat_lit 65535) (ec59007_951_1_3712 p)

private theorem ec59007_951_1_3715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1713 p) ec59007_951_1_1214 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1713 p) (Nat.add ec59007_951_1_1047 ec59007_951_1_1214) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1713 p) ec59007_951_1_1047 ec59007_951_1_1214 Bool.true Bool.true (ec59007_951_1_3714 p)

private theorem ec59007_951_1_3741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) (Nat.add ec59007_951_1_729 ec59007_951_1_821) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2177 p) ec59007_951_1_349 (ec59007_951_1_1175 p) ec59007_951_1_729 ec59007_951_1_821 (ec59007_951_1_2179 p ec59007_951_1_168 ec59007_951_1_549 (nat_lit 146625) (ec59007_951_1_2178 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 586884)) (ec59007_951_1_2931 p))) (ec59007_951_1_2185 p (ec59007_951_1_1145 p) ec59007_951_1_767 (nat_lit 32) (ec59007_951_1_2173 p ec59007_951_1_116 (ec59007_951_1_1145 p) (ec59007_951_1_1620 p) (ec59007_951_1_2762 p))) (ec59007_951_1_3686 p)

private theorem ec59007_951_1_3743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) ec59007_951_1_1372 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) (Nat.add ec59007_951_1_1086 ec59007_951_1_1372) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2182 p ec59007_951_1_1086 ec59007_951_1_1372 Bool.true Bool.false (ec59007_951_1_3741 p)

private theorem ec59007_951_1_3744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1713 p) (Nat.add ec59007_951_1_1047 ec59007_951_1_1214) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3715 p (ec59007_951_1_1725 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_904 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_882 p) ec59007_951_1_284) ec59007_951_1_770 ec59007_951_1_933 (ec59007_951_1_1719 p (ec59007_951_1_904 p) ec59007_951_1_676 (nat_lit 65536) (ec59007_951_1_1711 p ec59007_951_1_158 (ec59007_951_1_904 p) (ec59007_951_1_1142 p) (ec59007_951_1_1710 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_1713 p) (ec59007_951_1_882 p) ec59007_951_1_284 ec59007_951_1_566 ec59007_951_1_588 (ec59007_951_1_1716 p ec59007_951_1_25 (ec59007_951_1_882 p) ec59007_951_1_610 (ec59007_951_1_2511 p)) (ec59007_951_1_1893 p (nat_lit 1048576) (ec59007_951_1_2764 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_882 p)).2.1 ((ec59007_951_1_814 p).1 (ec59007_951_1_101 p) (ec59007_951_1_100 p))))

private theorem ec59007_951_1_3761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_304 (ec59007_951_1_882 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 706819010068484) ec59007_951_1_215 (ec59007_951_1_1610 p) (Nat.add ec59007_951_1_1047 ec59007_951_1_1214) ec59007_951_1_304 (ec59007_951_1_882 p) (Nat.mul (nat_lit 176704751403008) ec59007_951_1_403) (ec59007_951_1_314 ec59007_951_1_25) (ec59007_951_1_1893 p (nat_lit 176704751403008) (ec59007_951_1_2764 p)) (ec59007_951_1_1711 p ec59007_951_1_25 (ec59007_951_1_882 p) ec59007_951_1_610 (ec59007_951_1_2511 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3744 p)

private theorem ec59007_951_1_3783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1871 p) (Nat.add ec59007_951_1_570 ec59007_951_1_658) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1871 p) ec59007_951_1_304 (ec59007_951_1_882 p) ec59007_951_1_570 ec59007_951_1_658 (ec59007_951_1_1875 p ec59007_951_1_168 ec59007_951_1_396 (nat_lit 176704751403008) (ec59007_951_1_1869 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413638011224076)) (ec59007_951_1_2743 p))) (ec59007_951_1_1873 p ec59007_951_1_135 (ec59007_951_1_882 p) (ec59007_951_1_1371 p) (ec59007_951_1_1859 p)) (ec59007_951_1_3761 p)

private theorem ec59007_951_1_3784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1871 p) (Nat.mul (Nat.succ (nat_lit 1)) ec59007_951_1_1007) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1871 p) ec59007_951_1_1007 Bool.true (nat_lit 1) (ec59007_951_1_3783 p)

private theorem ec59007_951_1_3785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1871 p) ec59007_951_1_1037 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1871 p) (Nat.add ec59007_951_1_1050 ec59007_951_1_1037) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1871 p) ec59007_951_1_1050 ec59007_951_1_1037 Bool.true Bool.false (ec59007_951_1_3784 p)

private theorem ec59007_951_1_3804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1871 p) (Nat.add ec59007_951_1_1050 ec59007_951_1_1037) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3785 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1871 p) (ec59007_951_1_903 p) (ec59007_951_1_1134 p) ec59007_951_1_762 ec59007_951_1_590 (ec59007_951_1_1875 p (ec59007_951_1_882 p) ec59007_951_1_669 (nat_lit 2) (ec59007_951_1_1869 p ec59007_951_1_135 (ec59007_951_1_882 p) (ec59007_951_1_1371 p) (ec59007_951_1_1859 p))) (ec59007_951_1_1873 p ec59007_951_1_23 (ec59007_951_1_1134 p) ec59007_951_1_496 (ec59007_951_1_2598 p)) (ec59007_951_1_2563 p))

private theorem ec59007_951_1_3818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_320 (ec59007_951_1_1134 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1413638011224076) ec59007_951_1_212 (ec59007_951_1_1766 p) (Nat.add ec59007_951_1_1050 ec59007_951_1_1037) ec59007_951_1_320 (ec59007_951_1_1134 p) (Nat.mul (nat_lit 353409502806016) ec59007_951_1_454) (ec59007_951_1_307 ec59007_951_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1871 p) ec59007_951_1_168 ec59007_951_1_454 (nat_lit 353409502806016) (ec59007_951_1_1873 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413638011224076)) (ec59007_951_1_2743 p))) (ec59007_951_1_1869 p ec59007_951_1_23 (ec59007_951_1_1134 p) ec59007_951_1_496 (ec59007_951_1_2598 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3804 p)

private theorem ec59007_951_1_3819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) (Nat.add ec59007_951_1_1086 ec59007_951_1_1372) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3743 p (ec59007_951_1_2181 p ec59007_951_1_1318 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2177 p) (ec59007_951_1_1273 p) (ec59007_951_1_1336 p) ec59007_951_1_1117 ec59007_951_1_682 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2177 p) (ec59007_951_1_330 p) (ec59007_951_1_1145 p) ec59007_951_1_851 ec59007_951_1_793 (ec59007_951_1_2178 p ec59007_951_1_213 (ec59007_951_1_330 p) (ec59007_951_1_2029 p) (ec59007_951_1_2176 p)) (ec59007_951_1_2178 p ec59007_951_1_116 (ec59007_951_1_1145 p) (ec59007_951_1_1620 p) (ec59007_951_1_2762 p))) (ec59007_951_1_2173 p ec59007_951_1_71 (ec59007_951_1_1336 p) ec59007_951_1_539 (ec59007_951_1_2883 p)) (ec59007_951_1_3114 p)))

private theorem ec59007_951_1_3835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2177 p) (Nat.add ec59007_951_1_923 ec59007_951_1_1840) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2182 p ec59007_951_1_923 ec59007_951_1_1840 Bool.false Bool.true (ec59007_951_1_2181 p ec59007_951_1_862 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2177 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_330 p) (nat_lit 0) ec59007_951_1_829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2177 p)) (ec59007_951_1_2173 p ec59007_951_1_213 (ec59007_951_1_330 p) (ec59007_951_1_2029 p) (ec59007_951_1_2176 p)) (ec59007_951_1_2060 p))) (ec59007_951_1_3819 p)

private theorem ec59007_951_1_3865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_349 (ec59007_951_1_1366 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_577 (ec59007_951_1_2105 p) (Nat.add ec59007_951_1_923 ec59007_951_1_1840) ec59007_951_1_349 (ec59007_951_1_1366 p) ec59007_951_1_661 (Nat.mul (nat_lit 32) ec59007_951_1_686) (ec59007_951_1_2185 p ec59007_951_1_168 ec59007_951_1_571 (nat_lit 146625) (ec59007_951_1_2173 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 586884)) (ec59007_951_1_2931 p))) (ec59007_951_1_2179 p (ec59007_951_1_1336 p) ec59007_951_1_686 (nat_lit 32) (ec59007_951_1_2178 p ec59007_951_1_71 (ec59007_951_1_1336 p) ec59007_951_1_539 (ec59007_951_1_2883 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3835 p)

private theorem ec59007_951_1_3879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add ec59007_951_1_809 ec59007_951_1_834) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2758 p ec59007_951_1_320 (ec59007_951_1_1134 p) ec59007_951_1_809 ec59007_951_1_834 (ec59007_951_1_2778 p (nat_lit 353409502806016) (ec59007_951_1_3172 p)) (ec59007_951_1_2756 p ec59007_951_1_265 (ec59007_951_1_1134 p) (ec59007_951_1_2704 p) (ec59007_951_1_2750 p)) (ec59007_951_1_3818 p)

private theorem ec59007_951_1_3888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) ec59007_951_1_1306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add ec59007_951_1_1120 ec59007_951_1_1306) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2757 p ec59007_951_1_1120 ec59007_951_1_1306 Bool.true Bool.false (ec59007_951_1_3879 p)

private theorem ec59007_951_1_3901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) (Nat.add ec59007_951_1_611 ec59007_951_1_708) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2137 p ec59007_951_1_349 (ec59007_951_1_1366 p) ec59007_951_1_611 ec59007_951_1_708 (ec59007_951_1_2136 p ec59007_951_1_168 ec59007_951_1_407 (nat_lit 146625) (ec59007_951_1_2125 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38445252736)) (ec59007_951_1_2858 p))) (ec59007_951_1_2132 p (ec59007_951_1_1336 p) ec59007_951_1_615 (nat_lit 32) (ec59007_951_1_2129 p ec59007_951_1_82 (ec59007_951_1_1336 p) ec59007_951_1_583 (ec59007_951_1_2735 p))) (ec59007_951_1_3865 p)

private theorem ec59007_951_1_3902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_951_1_979) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2135 p ec59007_951_1_979 Bool.true (nat_lit 65535) (ec59007_951_1_3901 p)

private theorem ec59007_951_1_3907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) ec59007_951_1_1255 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) (Nat.add ec59007_951_1_1045 ec59007_951_1_1255) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2128 p) ec59007_951_1_1045 ec59007_951_1_1255 Bool.true Bool.true (ec59007_951_1_3902 p)

private theorem ec59007_951_1_3941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2128 p) (Nat.add ec59007_951_1_1045 ec59007_951_1_1255) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3907 p (ec59007_951_1_2135 p ec59007_951_1_1208 Bool.true (nat_lit 31) (ec59007_951_1_2137 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_1336 p)) (ec59007_951_1_1329 p ec59007_951_1_284) ec59007_951_1_685 ec59007_951_1_996 (ec59007_951_1_2136 p (ec59007_951_1_1336 p) ec59007_951_1_585 (nat_lit 65536) (ec59007_951_1_2125 p ec59007_951_1_82 (ec59007_951_1_1336 p) ec59007_951_1_583 (ec59007_951_1_2735 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_2128 p) (ec59007_951_1_1314 p) ec59007_951_1_284 ec59007_951_1_700 ec59007_951_1_612 (ec59007_951_1_2129 p ec59007_951_1_105 (ec59007_951_1_1314 p) (ec59007_951_1_1616 p) (ec59007_951_1_2130 p)) (ec59007_951_1_2228 p (nat_lit 1048576) (ec59007_951_1_2896 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_1314 p)).2.1 ((ec59007_951_1_1264 p).1 (ec59007_951_1_101 p) (ec59007_951_1_1315 p)))))

private theorem ec59007_951_1_3961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_337 (ec59007_951_1_1314 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 38445252736) ec59007_951_1_230 (ec59007_951_1_2091 p) (Nat.add ec59007_951_1_1045 ec59007_951_1_1255) ec59007_951_1_337 (ec59007_951_1_1314 p) (Nat.mul (nat_lit 299239424) ec59007_951_1_425) (ec59007_951_1_325 ec59007_951_1_105) (ec59007_951_1_2228 p (nat_lit 299239424) (ec59007_951_1_2896 p)) (ec59007_951_1_2125 p ec59007_951_1_105 (ec59007_951_1_1314 p) (ec59007_951_1_1616 p) (ec59007_951_1_2130 p)) (nat_lit 31) ((by decide +kernel)) (ec59007_951_1_3941 p)

private theorem ec59007_951_1_3995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2360 p) (Nat.add ec59007_951_1_673 ec59007_951_1_772) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2360 p) ec59007_951_1_337 (ec59007_951_1_1314 p) ec59007_951_1_673 ec59007_951_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2360 p) ec59007_951_1_168 ec59007_951_1_572 (nat_lit 299239424) (ec59007_951_1_2355 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1196957708)) (ec59007_951_1_2974 p))) (ec59007_951_1_2361 p ec59007_951_1_123 (ec59007_951_1_1314 p) (ec59007_951_1_1767 p) (ec59007_951_1_2835 p)) (ec59007_951_1_3961 p)

private theorem ec59007_951_1_3997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2360 p) ec59007_951_1_1652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2360 p) (Nat.add ec59007_951_1_1064 ec59007_951_1_1652) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2368 p ec59007_951_1_1064 ec59007_951_1_1652 Bool.true Bool.false (ec59007_951_1_3995 p)

private theorem ec59007_951_1_4006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add ec59007_951_1_1120 ec59007_951_1_1306) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3888 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2754 p) (ec59007_951_1_2374 p) (ec59007_951_1_2335 p) ec59007_951_1_1126 ec59007_951_1_540 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2754 p) (ec59007_951_1_2212 p) (ec59007_951_1_1134 p) ec59007_951_1_781 ec59007_951_1_826 (ec59007_951_1_2752 p ec59007_951_1_129 (ec59007_951_1_2212 p) (ec59007_951_1_2434 p) (ec59007_951_1_3010 p)) (ec59007_951_1_2752 p ec59007_951_1_265 (ec59007_951_1_1134 p) (ec59007_951_1_2704 p) (ec59007_951_1_2750 p))) (ec59007_951_1_2756 p (nat_lit 1) (ec59007_951_1_2335 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413640525254668)) (ec59007_951_1_3173 p)) (ec59007_951_1_3046 p))

private theorem ec59007_951_1_4043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2188 p) (Nat.add ec59007_951_1_1186 ec59007_951_1_1826) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3504 p (ec59007_951_1_3654 p)

private theorem ec59007_951_1_4051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2360 p) (Nat.add ec59007_951_1_1064 ec59007_951_1_1652) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3997 p (ec59007_951_1_2368 p ec59007_951_1_871 ec59007_951_1_1324 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2360 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_912 p) (nat_lit 0) ec59007_951_1_823 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2360 p)) (ec59007_951_1_2361 p ec59007_951_1_261 (ec59007_951_1_912 p) (ec59007_951_1_2142 p) (ec59007_951_1_2357 p)) ((ec59007_951_1_285 p (ec59007_951_1_288 p)).2.2.2.2.1 (ec59007_951_1_101 p) (ec59007_951_1_2061 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2360 p) (ec59007_951_1_1668 p) (ec59007_951_1_1547 p) ec59007_951_1_1123 ec59007_951_1_742 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2360 p) (ec59007_951_1_1314 p) (ec59007_951_1_912 p) ec59007_951_1_769 ec59007_951_1_845 (ec59007_951_1_2355 p ec59007_951_1_123 (ec59007_951_1_1314 p) (ec59007_951_1_1767 p) (ec59007_951_1_2835 p)) (ec59007_951_1_2355 p ec59007_951_1_261 (ec59007_951_1_912 p) (ec59007_951_1_2142 p) (ec59007_951_1_2357 p))) (ec59007_951_1_2361 p ec59007_951_1_21 (ec59007_951_1_1547 p) ec59007_951_1_511 (ec59007_951_1_2921 p)) (ec59007_951_1_2843 p)))

private theorem ec59007_951_1_4073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_350 (ec59007_951_1_1375 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 41314176) ec59007_951_1_426 (ec59007_951_1_2119 p) (Nat.add ec59007_951_1_1186 ec59007_951_1_1826) ec59007_951_1_350 (ec59007_951_1_1375 p) (Nat.mul (nat_lit 322575) ec59007_951_1_741) (Nat.mul (nat_lit 64) ec59007_951_1_771) (ec59007_951_1_2207 p ec59007_951_1_168 ec59007_951_1_741 (nat_lit 322575) (ec59007_951_1_2195 p ec59007_951_1_16 ec59007_951_1_168 (ec59007_951_1_1029 p) (ec59007_951_1_2881 p))) (ec59007_951_1_2208 p (ec59007_951_1_1352 p) ec59007_951_1_771 (nat_lit 64) (ec59007_951_1_2190 p ec59007_951_1_147 (ec59007_951_1_1352 p) (ec59007_951_1_1188 p) (ec59007_951_1_2767 p))) (nat_lit 31) ((by decide +kernel)) (ec59007_951_1_4043 p)

private theorem ec59007_951_1_4091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_337 (ec59007_951_1_1547 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_605 (ec59007_951_1_2293 p) ec59007_951_1_1967 ec59007_951_1_337 (ec59007_951_1_1547 p) ec59007_951_1_706 ec59007_951_1_709 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2360 p) ec59007_951_1_168 ec59007_951_1_562 (nat_lit 299239424) (ec59007_951_1_2361 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1196957708)) (ec59007_951_1_2974 p))) (ec59007_951_1_2355 p ec59007_951_1_21 (ec59007_951_1_1547 p) ec59007_951_1_511 (ec59007_951_1_2921 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4051 p)

private theorem ec59007_951_1_4108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) (Nat.add ec59007_951_1_687 ec59007_951_1_873) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2319 p ec59007_951_1_350 (ec59007_951_1_1375 p) ec59007_951_1_687 ec59007_951_1_873 (ec59007_951_1_2317 p ec59007_951_1_168 ec59007_951_1_501 (nat_lit 322575) (ec59007_951_1_2306 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1291068)) (ec59007_951_1_2956 p))) (ec59007_951_1_2312 p (ec59007_951_1_1352 p) ec59007_951_1_835 (nat_lit 64) (ec59007_951_1_2305 p ec59007_951_1_229 (ec59007_951_1_1352 p) (ec59007_951_1_1939 p) (ec59007_951_1_2307 p))) (ec59007_951_1_4073 p)

private theorem ec59007_951_1_4109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) ec59007_951_1_1368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) (Nat.add ec59007_951_1_1118 ec59007_951_1_1368) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2321 p ec59007_951_1_1118 ec59007_951_1_1368 Bool.true Bool.false (ec59007_951_1_4108 p)

private theorem ec59007_951_1_4126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) (Nat.add ec59007_951_1_673 ec59007_951_1_772) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2480 p ec59007_951_1_337 (ec59007_951_1_1547 p) ec59007_951_1_673 ec59007_951_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2477 p) ec59007_951_1_168 ec59007_951_1_572 (nat_lit 299239424) (ec59007_951_1_2478 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1196957708)) (ec59007_951_1_3017 p))) (ec59007_951_1_2476 p ec59007_951_1_123 (ec59007_951_1_1547 p) (ec59007_951_1_1879 p) (ec59007_951_1_2864 p)) (ec59007_951_1_4091 p)

private theorem ec59007_951_1_4130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) ec59007_951_1_1652 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) (Nat.add ec59007_951_1_1064 ec59007_951_1_1652) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2479 p ec59007_951_1_1064 ec59007_951_1_1652 Bool.true Bool.true (ec59007_951_1_4126 p)

private theorem ec59007_951_1_4181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) (Nat.add ec59007_951_1_1118 ec59007_951_1_1368) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4109 p (ec59007_951_1_2320 p ec59007_951_1_1319 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2301 p) (ec59007_951_1_1503 p) (ec59007_951_1_1578 p) ec59007_951_1_1101 ec59007_951_1_759 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2301 p) (ec59007_951_1_351 p) (ec59007_951_1_1352 p) ec59007_951_1_740 ec59007_951_1_843 (ec59007_951_1_2306 p ec59007_951_1_10 (ec59007_951_1_351 p) ec59007_951_1_574 (ec59007_951_1_2906 p)) (ec59007_951_1_2306 p ec59007_951_1_229 (ec59007_951_1_1352 p) (ec59007_951_1_1939 p) (ec59007_951_1_2307 p))) (ec59007_951_1_2305 p ec59007_951_1_136 (ec59007_951_1_1578 p) (ec59007_951_1_978 p) (ec59007_951_1_2824 p)) (ec59007_951_1_3188 p)))

private theorem ec59007_951_1_4249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2301 p) (Nat.add ec59007_951_1_857 ec59007_951_1_1856) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2321 p ec59007_951_1_857 ec59007_951_1_1856 Bool.true Bool.true (ec59007_951_1_2320 p ec59007_951_1_798 Bool.true (nat_lit 63) (ec59007_951_1_2319 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_351 p) (nat_lit 0) ec59007_951_1_723 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2301 p)) (ec59007_951_1_2305 p ec59007_951_1_10 (ec59007_951_1_351 p) ec59007_951_1_574 (ec59007_951_1_2906 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_969 p) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_975 p) (ec59007_951_1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_1113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_975 p) (nat_lit 0) ec59007_951_1_433 (ec59007_951_1_1359 p) (ec59007_951_1_2186 p) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_1817 p Bool.true Bool.false (ec59007_951_1_1499 p Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1342 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_242 p) (nat_lit 0) ec59007_951_1_210 (ec59007_951_1_1364 p) (ec59007_951_1_2481 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_984 p) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_922 p) (ec59007_951_1_984 p) (ec59007_951_1_3067 p) (ec59007_951_1_1705 p)) (ec59007_951_1_1467 p)))) (ec59007_951_1_2842 p))) (ec59007_951_1_2009 p)) (ec59007_951_1_1925 p)))) (ec59007_951_1_4181 p)

private theorem ec59007_951_1_4283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_350 (ec59007_951_1_1619 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_535 (ec59007_951_1_2266 p) (Nat.add ec59007_951_1_857 ec59007_951_1_1856) ec59007_951_1_350 (ec59007_951_1_1619 p) ec59007_951_1_697 ec59007_951_1_844 (ec59007_951_1_2312 p ec59007_951_1_168 ec59007_951_1_575 (nat_lit 322575) (ec59007_951_1_2305 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1291068)) (ec59007_951_1_2956 p))) (ec59007_951_1_2317 p (ec59007_951_1_1578 p) ec59007_951_1_779 (nat_lit 64) (ec59007_951_1_2306 p ec59007_951_1_136 (ec59007_951_1_1578 p) (ec59007_951_1_978 p) (ec59007_951_1_2824 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4249 p)

private theorem ec59007_951_1_4290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2477 p) (Nat.add ec59007_951_1_1064 ec59007_951_1_1652) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4130 p (ec59007_951_1_3273 p)

private theorem ec59007_951_1_4316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) (Nat.add ec59007_951_1_687 ec59007_951_1_773) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2454 p) ec59007_951_1_350 (ec59007_951_1_1619 p) ec59007_951_1_687 ec59007_951_1_773 (ec59007_951_1_2461 p ec59007_951_1_168 ec59007_951_1_501 (nat_lit 322575) (ec59007_951_1_2457 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1291068)) (ec59007_951_1_3012 p))) (ec59007_951_1_2462 p (ec59007_951_1_1578 p) ec59007_951_1_723 (nat_lit 64) (ec59007_951_1_2455 p ec59007_951_1_10 (ec59007_951_1_1578 p) ec59007_951_1_574 (ec59007_951_1_2954 p))) (ec59007_951_1_4283 p)

private theorem ec59007_951_1_4319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) ec59007_951_1_1373 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) (Nat.add ec59007_951_1_1068 ec59007_951_1_1373) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2464 p ec59007_951_1_1068 ec59007_951_1_1373 Bool.true Bool.false (ec59007_951_1_4316 p)

private theorem ec59007_951_1_4328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_337 (ec59007_951_1_1694 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_605 (ec59007_951_1_2423 p) ec59007_951_1_1967 ec59007_951_1_337 (ec59007_951_1_1694 p) ec59007_951_1_706 ec59007_951_1_709 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2477 p) ec59007_951_1_168 ec59007_951_1_562 (nat_lit 299239424) (ec59007_951_1_2476 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1196957708)) (ec59007_951_1_3017 p))) (ec59007_951_1_2478 p ec59007_951_1_21 (ec59007_951_1_1694 p) ec59007_951_1_511 (ec59007_951_1_2955 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4290 p)

private theorem ec59007_951_1_4364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add ec59007_951_1_667 ec59007_951_1_792) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2700 p ec59007_951_1_337 (ec59007_951_1_1694 p) ec59007_951_1_667 ec59007_951_1_792 (ec59007_951_1_2717 p (nat_lit 299239424) (ec59007_951_1_3169 p)) (ec59007_951_1_2691 p ec59007_951_1_149 (ec59007_951_1_1694 p) (ec59007_951_1_2276 p) (ec59007_951_1_2962 p)) (ec59007_951_1_4328 p)

private theorem ec59007_951_1_4372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) ec59007_951_1_1811 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add ec59007_951_1_1075 ec59007_951_1_1811) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2699 p ec59007_951_1_1075 ec59007_951_1_1811 Bool.true Bool.true (ec59007_951_1_4364 p)

private theorem ec59007_951_1_4382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) (Nat.add ec59007_951_1_1068 ec59007_951_1_1373) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4319 p (ec59007_951_1_2465 p ec59007_951_1_1332 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2454 p) (ec59007_951_1_1697 p) (ec59007_951_1_1755 p) ec59007_951_1_1097 ec59007_951_1_759 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2454 p) (ec59007_951_1_330 p) (ec59007_951_1_1578 p) ec59007_951_1_843 ec59007_951_1_740 (ec59007_951_1_2457 p ec59007_951_1_229 (ec59007_951_1_330 p) (ec59007_951_1_2294 p) (ec59007_951_1_2459 p)) (ec59007_951_1_2457 p ec59007_951_1_10 (ec59007_951_1_1578 p) ec59007_951_1_574 (ec59007_951_1_2954 p))) (ec59007_951_1_2455 p ec59007_951_1_136 (ec59007_951_1_1755 p) (ec59007_951_1_1786 p) (ec59007_951_1_2856 p)) (ec59007_951_1_3190 p)))

private theorem ec59007_951_1_4403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2454 p) (Nat.add ec59007_951_1_928 ec59007_951_1_1819) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2464 p ec59007_951_1_928 ec59007_951_1_1819 Bool.false Bool.true (ec59007_951_1_2465 p ec59007_951_1_881 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2454 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_330 p) (nat_lit 0) ec59007_951_1_835 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2454 p)) (ec59007_951_1_2455 p ec59007_951_1_229 (ec59007_951_1_330 p) (ec59007_951_1_2294 p) (ec59007_951_1_2459 p)) (ec59007_951_1_2060 p))) (ec59007_951_1_4382 p)

private theorem ec59007_951_1_4423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_350 (ec59007_951_1_1776 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_535 (ec59007_951_1_2392 p) (Nat.add ec59007_951_1_928 ec59007_951_1_1819) ec59007_951_1_350 (ec59007_951_1_1776 p) ec59007_951_1_697 ec59007_951_1_844 (ec59007_951_1_2462 p ec59007_951_1_168 ec59007_951_1_575 (nat_lit 322575) (ec59007_951_1_2455 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1291068)) (ec59007_951_1_3012 p))) (ec59007_951_1_2461 p (ec59007_951_1_1755 p) ec59007_951_1_779 (nat_lit 64) (ec59007_951_1_2457 p ec59007_951_1_136 (ec59007_951_1_1755 p) (ec59007_951_1_1786 p) (ec59007_951_1_2856 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4403 p)

private theorem ec59007_951_1_4438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) (Nat.add ec59007_951_1_510 ec59007_951_1_796) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2421 p ec59007_951_1_350 (ec59007_951_1_1776 p) ec59007_951_1_510 ec59007_951_1_796 (ec59007_951_1_2420 p ec59007_951_1_168 ec59007_951_1_373 (nat_lit 322575) (ec59007_951_1_2412 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84577878272)) (ec59007_951_1_2926 p))) (ec59007_951_1_2424 p (ec59007_951_1_1755 p) ec59007_951_1_665 (nat_lit 64) (ec59007_951_1_2410 p ec59007_951_1_155 (ec59007_951_1_1755 p) (ec59007_951_1_1898 p) (ec59007_951_1_2411 p))) (ec59007_951_1_4423 p)

private theorem ec59007_951_1_4441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_951_1_1040) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2422 p ec59007_951_1_1040 Bool.true (nat_lit 65535) (ec59007_951_1_4438 p)

private theorem ec59007_951_1_4443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) ec59007_951_1_1243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) (Nat.add ec59007_951_1_1077 ec59007_951_1_1243) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2409 p) ec59007_951_1_1077 ec59007_951_1_1243 Bool.true Bool.true (ec59007_951_1_4441 p)

private theorem ec59007_951_1_4468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2409 p) (Nat.add ec59007_951_1_1077 ec59007_951_1_1243) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4443 p (ec59007_951_1_2422 p ec59007_951_1_1205 Bool.true (nat_lit 63) (ec59007_951_1_2421 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_1755 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1726 p) ec59007_951_1_284) ec59007_951_1_780 ec59007_951_1_956 (ec59007_951_1_2420 p (ec59007_951_1_1755 p) ec59007_951_1_724 (nat_lit 65536) (ec59007_951_1_2412 p ec59007_951_1_155 (ec59007_951_1_1755 p) (ec59007_951_1_1898 p) (ec59007_951_1_2411 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_2409 p) (ec59007_951_1_1726 p) ec59007_951_1_284 ec59007_951_1_541 ec59007_951_1_536 (ec59007_951_1_2410 p ec59007_951_1_4 (ec59007_951_1_1726 p) ec59007_951_1_543 (ec59007_951_1_2850 p)) (ec59007_951_1_2491 p (nat_lit 1048576) (ec59007_951_1_2967 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_1726 p)).2.1 ((ec59007_951_1_1686 p).1 (ec59007_951_1_101 p) (ec59007_951_1_2151 p)))))

private theorem ec59007_951_1_4476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_296 (ec59007_951_1_1726 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 84577878272) ec59007_951_1_257 (ec59007_951_1_2367 p) (Nat.add ec59007_951_1_1077 ec59007_951_1_1243) ec59007_951_1_296 (ec59007_951_1_1726 p) (Nat.mul (nat_lit 329268224) ec59007_951_1_378) (ec59007_951_1_305 ec59007_951_1_4) (ec59007_951_1_2491 p (nat_lit 329268224) (ec59007_951_1_2967 p)) (ec59007_951_1_2412 p ec59007_951_1_4 (ec59007_951_1_1726 p) ec59007_951_1_543 (ec59007_951_1_2850 p)) (nat_lit 63) ((by decide +kernel)) (ec59007_951_1_4468 p)

private theorem ec59007_951_1_4498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add ec59007_951_1_705 ec59007_951_1_836) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2700 p ec59007_951_1_296 (ec59007_951_1_1726 p) ec59007_951_1_705 ec59007_951_1_836 (ec59007_951_1_2717 p (nat_lit 329268224) (ec59007_951_1_3169 p)) (ec59007_951_1_2691 p ec59007_951_1_237 (ec59007_951_1_1726 p) (ec59007_951_1_2566 p) (ec59007_951_1_2695 p)) (ec59007_951_1_4476 p)

private theorem ec59007_951_1_4502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) ec59007_951_1_1335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add ec59007_951_1_1085 ec59007_951_1_1335) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2699 p ec59007_951_1_1085 ec59007_951_1_1335 Bool.true Bool.false (ec59007_951_1_4498 p)

private theorem ec59007_951_1_4523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add ec59007_951_1_1085 ec59007_951_1_1335) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4502 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2693 p) (ec59007_951_1_2248 p) (ec59007_951_1_2212 p) ec59007_951_1_1127 ec59007_951_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2693 p) (ec59007_951_1_1694 p) (ec59007_951_1_1726 p) ec59007_951_1_805 ec59007_951_1_825 (ec59007_951_1_2698 p ec59007_951_1_149 (ec59007_951_1_1694 p) (ec59007_951_1_2276 p) (ec59007_951_1_2962 p)) (ec59007_951_1_2698 p ec59007_951_1_237 (ec59007_951_1_1726 p) (ec59007_951_1_2566 p) (ec59007_951_1_2695 p))) (ec59007_951_1_2691 p ec59007_951_1_13 (ec59007_951_1_2212 p) ec59007_951_1_488 (ec59007_951_1_3051 p)) (ec59007_951_1_3022 p))

private theorem ec59007_951_1_4755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2693 p) (Nat.add ec59007_951_1_1075 ec59007_951_1_1811) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4372 p (ec59007_951_1_4523 p)

private theorem ec59007_951_1_4760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_353 (ec59007_951_1_2212 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 2514030604) ec59007_951_1_361 (ec59007_951_1_2684 p) (Nat.add ec59007_951_1_1075 ec59007_951_1_1811) ec59007_951_1_353 (ec59007_951_1_2212 p) (Nat.mul (nat_lit 628507648) ec59007_951_1_593) (ec59007_951_1_473 ec59007_951_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2693 p) ec59007_951_1_168 ec59007_951_1_593 (nat_lit 628507648) (ec59007_951_1_2691 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2514030604)) (ec59007_951_1_3108 p))) (ec59007_951_1_2698 p ec59007_951_1_13 (ec59007_951_1_2212 p) ec59007_951_1_488 (ec59007_951_1_3051 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4755 p)

private theorem ec59007_951_1_4763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add ec59007_951_1_795 ec59007_951_1_760) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2758 p ec59007_951_1_353 (ec59007_951_1_2212 p) ec59007_951_1_795 ec59007_951_1_760 (ec59007_951_1_2778 p (nat_lit 628507648) (ec59007_951_1_3172 p)) (ec59007_951_1_2756 p ec59007_951_1_129 (ec59007_951_1_2212 p) (ec59007_951_1_2434 p) (ec59007_951_1_3010 p)) (ec59007_951_1_4760 p)

private theorem ec59007_951_1_4764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) ec59007_951_1_1801 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add ec59007_951_1_1099 ec59007_951_1_1801) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2757 p ec59007_951_1_1099 ec59007_951_1_1801 Bool.true Bool.true (ec59007_951_1_4763 p)

private theorem ec59007_951_1_4794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2754 p) (Nat.add ec59007_951_1_1099 ec59007_951_1_1801) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4764 p (ec59007_951_1_4006 p)

private theorem ec59007_951_1_4799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_340 (ec59007_951_1_2335 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_525 (ec59007_951_1_2738 p) (Nat.add ec59007_951_1_1099 ec59007_951_1_1801) ec59007_951_1_340 (ec59007_951_1_2335 p) (Nat.mul (nat_lit 353410131313664) ec59007_951_1_670) ec59007_951_1_625 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2754 p) ec59007_951_1_168 ec59007_951_1_670 (nat_lit 353410131313664) (ec59007_951_1_2756 p ec59007_951_1_80 ec59007_951_1_168 (ec59007_951_1_2366 p) (ec59007_951_1_3080 p))) (ec59007_951_1_2752 p (nat_lit 1) (ec59007_951_1_2335 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413640525254668)) (ec59007_951_1_3173 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4794 p)

private theorem ec59007_951_1_4800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) (Nat.add ec59007_951_1_736 ec59007_951_1_670) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2769 p) ec59007_951_1_340 (ec59007_951_1_2335 p) ec59007_951_1_736 ec59007_951_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2769 p) ec59007_951_1_168 ec59007_951_1_625 (nat_lit 353410131313664) (ec59007_951_1_2770 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413640525254668)) (ec59007_951_1_3176 p))) (ec59007_951_1_2774 p ec59007_951_1_80 (ec59007_951_1_2335 p) ec59007_951_1_497 (ec59007_951_1_3100 p)) (ec59007_951_1_4799 p)

private theorem ec59007_951_1_4801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) ec59007_951_1_1322 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) (Nat.add ec59007_951_1_1020 ec59007_951_1_1322) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2776 p ec59007_951_1_1020 ec59007_951_1_1322 Bool.true Bool.false (ec59007_951_1_4800 p)

private theorem ec59007_951_1_4808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) (Nat.add ec59007_951_1_1020 ec59007_951_1_1322) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4801 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2769 p) (ec59007_951_1_2385 p) (ec59007_951_1_2417 p) ec59007_951_1_1104 ec59007_951_1_760 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2769 p) (ec59007_951_1_330 p) (ec59007_951_1_2335 p) ec59007_951_1_826 ec59007_951_1_744 (ec59007_951_1_2770 p ec59007_951_1_265 (ec59007_951_1_330 p) (ec59007_951_1_2737 p) (ec59007_951_1_2773 p)) (ec59007_951_1_2770 p ec59007_951_1_80 (ec59007_951_1_2335 p) ec59007_951_1_497 (ec59007_951_1_3100 p))) (ec59007_951_1_2774 p ec59007_951_1_129 (ec59007_951_1_2417 p) (ec59007_951_1_2427 p) (ec59007_951_1_3015 p)) (ec59007_951_1_2377 p))

private theorem ec59007_951_1_4811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2769 p) (Nat.add ec59007_951_1_878 ec59007_951_1_1761) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2776 p ec59007_951_1_878 ec59007_951_1_1761 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2769 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_330 p) (nat_lit 0) ec59007_951_1_834 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2769 p)) (ec59007_951_1_2774 p ec59007_951_1_265 (ec59007_951_1_330 p) (ec59007_951_1_2737 p) (ec59007_951_1_2773 p)) (ec59007_951_1_2060 p)) (ec59007_951_1_4808 p)

private theorem ec59007_951_1_4814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_340 (ec59007_951_1_2417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_525 (ec59007_951_1_2760 p) (Nat.add ec59007_951_1_878 ec59007_951_1_1761) ec59007_951_1_340 (ec59007_951_1_2417 p) (Nat.mul (nat_lit 353410131313664) ec59007_951_1_540) ec59007_951_1_781 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2769 p) ec59007_951_1_168 ec59007_951_1_540 (nat_lit 353410131313664) (ec59007_951_1_2774 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1413640525254668)) (ec59007_951_1_3176 p))) (ec59007_951_1_2770 p ec59007_951_1_129 (ec59007_951_1_2417 p) (ec59007_951_1_2427 p) (ec59007_951_1_3015 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4811 p)

private theorem ec59007_951_1_4819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2781 p) (Nat.add ec59007_951_1_618 ec59007_951_1_663) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2781 p) ec59007_951_1_340 (ec59007_951_1_2417 p) ec59007_951_1_618 ec59007_951_1_663 (ec59007_951_1_2785 p ec59007_951_1_168 ec59007_951_1_412 (nat_lit 353410131313664) (ec59007_951_1_2784 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11309124202037284)) (ec59007_951_1_3079 p))) (ec59007_951_1_2780 p ec59007_951_1_115 (ec59007_951_1_2417 p) (ec59007_951_1_2525 p) (ec59007_951_1_2782 p)) (ec59007_951_1_4814 p)

private theorem ec59007_951_1_4820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2781 p) (Nat.mul (Nat.succ (nat_lit 7)) ec59007_951_1_1001) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2781 p) ec59007_951_1_1001 Bool.true (nat_lit 7) (ec59007_951_1_4819 p)

private theorem ec59007_951_1_4821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2781 p) ec59007_951_1_1041 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2781 p) (Nat.add ec59007_951_1_1048 ec59007_951_1_1041) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2781 p) ec59007_951_1_1048 ec59007_951_1_1041 Bool.true Bool.false (ec59007_951_1_4820 p)

private theorem ec59007_951_1_4824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2781 p) (Nat.add ec59007_951_1_1048 ec59007_951_1_1041) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4821 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2781 p) (ec59007_951_1_2435 p) (ec59007_951_1_2489 p) ec59007_951_1_788 ec59007_951_1_548 (ec59007_951_1_2785 p (ec59007_951_1_2417 p) ec59007_951_1_710 (nat_lit 8) (ec59007_951_1_2784 p ec59007_951_1_115 (ec59007_951_1_2417 p) (ec59007_951_1_2525 p) (ec59007_951_1_2782 p))) (ec59007_951_1_2780 p ec59007_951_1_64 (ec59007_951_1_2489 p) ec59007_951_1_602 (ec59007_951_1_3023 p)) (ec59007_951_1_2866 p))

private theorem ec59007_951_1_4825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_344 (ec59007_951_1_2489 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 11309124202037284) ec59007_951_1_248 (ec59007_951_1_2775 p) (Nat.add ec59007_951_1_1048 ec59007_951_1_1041) ec59007_951_1_344 (ec59007_951_1_2489 p) (Nat.mul (nat_lit 2827281050509312) ec59007_951_1_391) (ec59007_951_1_309 ec59007_951_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2781 p) ec59007_951_1_168 ec59007_951_1_391 (nat_lit 2827281050509312) (ec59007_951_1_2780 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11309124202037284)) (ec59007_951_1_3079 p))) (ec59007_951_1_2784 p ec59007_951_1_64 (ec59007_951_1_2489 p) ec59007_951_1_602 (ec59007_951_1_3023 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_4824 p)

private theorem ec59007_951_1_4826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) (Nat.add ec59007_951_1_600 ec59007_951_1_695) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2581 p ec59007_951_1_344 (ec59007_951_1_2489 p) ec59007_951_1_600 ec59007_951_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2571 p) ec59007_951_1_168 ec59007_951_1_384 (nat_lit 2827281050509312) (ec59007_951_1_2573 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11309124202037256)) (ec59007_951_1_2961 p))) (ec59007_951_1_2570 p ec59007_951_1_160 (ec59007_951_1_2489 p) ec59007_951_1_965 (ec59007_951_1_2572 p)) (ec59007_951_1_4825 p)

private theorem ec59007_951_1_4827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) ec59007_951_1_754 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) (Nat.add ec59007_951_1_1000 ec59007_951_1_754) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2579 p ec59007_951_1_1000 ec59007_951_1_754 Bool.true Bool.true (ec59007_951_1_4826 p)

private theorem ec59007_951_1_4828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) (Nat.add ec59007_951_1_1000 ec59007_951_1_754) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4827 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2571 p) ec59007_951_1_531 Bool.true (nat_lit 2827281050509295) (ec59007_951_1_2581 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2571 p)) (ec59007_951_1_3020 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_951_1_4830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2571 p) (Nat.add ec59007_951_1_952 ec59007_951_1_1222) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2579 p ec59007_951_1_952 ec59007_951_1_1222 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2571 p) ec59007_951_1_302 ec59007_951_1_352 ec59007_951_1_520 ec59007_951_1_514 (ec59007_951_1_2573 p ec59007_951_1_67 ec59007_951_1_302 ec59007_951_1_509 (ec59007_951_1_2898 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2571 p) ec59007_951_1_168 ec59007_951_1_464 (nat_lit 16) (ec59007_951_1_3020 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_951_1_302 ec59007_951_1_352 ec59007_951_1_896)) (ec59007_951_1_4828 p)

private theorem ec59007_951_1_4832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_951_1_302 (ec59007_951_1_2489 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 11309124202037256) ec59007_951_1_224 (ec59007_951_1_2557 p) (Nat.add ec59007_951_1_952 ec59007_951_1_1222) ec59007_951_1_302 (ec59007_951_1_2489 p) (ec59007_951_1_298 ec59007_951_1_67) (ec59007_951_1_335 ec59007_951_1_160) (ec59007_951_1_2570 p ec59007_951_1_67 ec59007_951_1_302 ec59007_951_1_509 (ec59007_951_1_2898 p)) (ec59007_951_1_2573 p ec59007_951_1_160 (ec59007_951_1_2489 p) ec59007_951_1_965 (ec59007_951_1_2572 p)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec59007_951_1_4830 p)

private theorem ec59007_951_1_4833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2803 p) (Nat.add ec59007_951_1_542 ec59007_951_1_666) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2803 p) ec59007_951_1_302 (ec59007_951_1_2489 p) ec59007_951_1_542 ec59007_951_1_666 (ec59007_951_1_2804 p ec59007_951_1_26 ec59007_951_1_302 (ec59007_951_1_2539 p) (ec59007_951_1_3033 p)) (ec59007_951_1_3034 p) (ec59007_951_1_4832 p)

private theorem ec59007_951_1_4834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2803 p) (Nat.add ec59007_951_1_1152 ec59007_951_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2803 p) ec59007_951_1_1152 ec59007_951_1_1005 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_951_1_2803 p) (ec59007_951_1_2522 p) (ec59007_951_1_2506 p) ec59007_951_1_409 ec59007_951_1_982 (ec59007_951_1_2804 p (nat_lit 1) (ec59007_951_1_2522 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_951_1_3105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_2803 p) ec59007_951_1_302 (ec59007_951_1_2489 p) ec59007_951_1_489 ec59007_951_1_666 (ec59007_951_1_2801 p ec59007_951_1_26 ec59007_951_1_302 (ec59007_951_1_2539 p) (ec59007_951_1_3033 p)) (ec59007_951_1_3034 p)) (ec59007_951_1_2507 p)) (ec59007_951_1_4833 p)

private theorem ec59007_951_1_4840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_2522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2489 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 16) ec59007_951_1_282 (ec59007_951_1_2797 p) (Nat.add ec59007_951_1_1152 ec59007_951_1_1005) (ec59007_951_1_2522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec59007_951_1_2489 p)) (ec59007_951_1_336 (nat_lit 1)) (Nat.mul (nat_lit 2) ec59007_951_1_659) (ec59007_951_1_2801 p (nat_lit 1) (ec59007_951_1_2522 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec59007_951_1_3105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2803 p) (ec59007_951_1_2489 p) ec59007_951_1_659 (nat_lit 2) (ec59007_951_1_2804 p ec59007_951_1_109 (ec59007_951_1_2489 p) (ec59007_951_1_2560 p) (ec59007_951_1_2806 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec59007_951_1_4834 p)

private theorem ec59007_951_1_4933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LT.lt Real Real.instLT (ec59007_951_1_874 p) (ec59007_951_1_2584 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_951_1_2584 p) (ec59007_951_1_874 p) h

private theorem ec59007_951_1_4934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2586 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_874 p) (ec59007_951_1_2586 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1 (ec59007_951_1_4933 p h)

private theorem ec59007_951_1_4937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_2522 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ ec59007_951_1_2527 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec59007_951_1_2526 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_951_1_2586 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (ec59007_951_1_2526 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_902 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_2586 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_951_1_2578 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_902 p) ((ec59007_951_1_890 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_169 p) (ec59007_951_1_872 p) ((ec59007_951_1_126 p).2.1 (ec59007_951_1_3068 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_872 p) (ec59007_951_1_169 p) (ec59007_951_1_1313 p)))))) (ec59007_951_1_4934 p h))

private theorem ec59007_951_1_4938_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec59007_951_1_2522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec59007_951_1_2489 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_951_1_2584 p) (ec59007_951_1_874 p))) ↦ ec59007_951_1_205 (ec59007_951_1_2522 p) (ec59007_951_1_2489 p) (ec59007_951_1_4937 p h) (ec59007_951_1_4840 p)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4938_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4938_q842_oai
