-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3749_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:33:49.085712+00:00
-- url     : https://prove2.me/submissions/b3cbd08e-fd0f-4ea3-a6f1-c1e54dc71ba5

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_19.hex_d4.Def_OAIQ842AE009
import Theorems.hex_fa.hex_8a.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3725_q842
import Theorems.hex_fc.hex_13.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3731_q842
import Theorems.hex_9d.hex_63.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1_3733_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_d2.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_q842
import Theorems.hex_30.hex_b3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_q842
import Theorems.hex_57.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_q842
import Theorems.hex_04.hex_04.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_29.hex_83.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kinv_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_32.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_inv_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_d7.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_f1.hex_73.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt_q842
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
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842
import Theorems.hex_7c.hex_ae.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_q842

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
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

private theorem ec41470_2000_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2114139587521598222256452) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2114139587521598222256452) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2114139587521598222256452) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_121 (ec41470_2000_1_290 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)

private theorem ec41470_2000_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_2000_1_292 p r)

private theorem ec41470_2000_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) ec41470_2000_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_2000_1_19)) (Nat.mul n ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_19 ec41470_2000_1_154

private theorem ec41470_2000_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_120 (ec41470_2000_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_120 (ec41470_2000_1_31 p r) (ec41470_2000_1_289 p) (ec41470_2000_1_295 p r)

private theorem ec41470_2000_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_115 (ec41470_2000_1_287 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_115 (ec41470_2000_1_47 p) (ec41470_2000_1_287 p) (ec41470_2000_1_311 p r)

private theorem ec41470_2000_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_112 (ec41470_2000_1_285 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_112 (ec41470_2000_1_89 p) (ec41470_2000_1_285 p) (ec41470_2000_1_312 p r)

private theorem ec41470_2000_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_111 (ec41470_2000_1_283 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_111 (ec41470_2000_1_88 p) (ec41470_2000_1_283 p) (ec41470_2000_1_314 p r)

private theorem ec41470_2000_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_108 (ec41470_2000_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_108 (ec41470_2000_1_90 p) (ec41470_2000_1_282 p) (ec41470_2000_1_315 p r)

private theorem ec41470_2000_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_105 (ec41470_2000_1_281 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_105 (ec41470_2000_1_56 p) (ec41470_2000_1_281 p) (ec41470_2000_1_318 p r)

private theorem ec41470_2000_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_103 (ec41470_2000_1_279 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_103 (ec41470_2000_1_99 p) (ec41470_2000_1_279 p) (ec41470_2000_1_322 p r)

private theorem ec41470_2000_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_101 (ec41470_2000_1_275 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_101 (ec41470_2000_1_114 p) (ec41470_2000_1_275 p) (ec41470_2000_1_327 p r)

private theorem ec41470_2000_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_100 (ec41470_2000_1_273 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_100 (ec41470_2000_1_41 p) (ec41470_2000_1_273 p) (ec41470_2000_1_334 p r)

private theorem ec41470_2000_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_97 (ec41470_2000_1_269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_97 ec41470_2000_1_106 (ec41470_2000_1_269 p) (ec41470_2000_1_338 p r)

private theorem ec41470_2000_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_95 (ec41470_2000_1_266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_95 (ec41470_2000_1_18 p) (ec41470_2000_1_266 p) (ec41470_2000_1_344 p r)

private theorem ec41470_2000_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_91 (ec41470_2000_1_263 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_91 (ec41470_2000_1_14 p) (ec41470_2000_1_263 p) (ec41470_2000_1_352 p r)

private theorem ec41470_2000_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_82 (ec41470_2000_1_261 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_82 ec41470_2000_1_13 (ec41470_2000_1_261 p) (ec41470_2000_1_356 p r)

private theorem ec41470_2000_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13)) (Nat.mul (nat_lit 10) ec41470_2000_1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_13 ec41470_2000_1_161 (nat_lit 10) (ec41470_2000_1_364 p r)

private theorem ec41470_2000_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) (Nat.mul (nat_lit 256) ec41470_2000_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_298 p r ec41470_2000_1_13 ec41470_2000_1_160 (nat_lit 256) (ec41470_2000_1_365 p r)

private theorem ec41470_2000_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_76 (ec41470_2000_1_258 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_76 (ec41470_2000_1_75 p) (ec41470_2000_1_258 p) (ec41470_2000_1_363 p r)

private theorem ec41470_2000_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_16 ec41470_2000_1_153 → @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) ec41470_2000_1_16 ec41470_2000_1_165 ec41470_2000_1_153 (ec41470_2000_1_367 p r)

private theorem ec41470_2000_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_73 (ec41470_2000_1_255 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_73 ec41470_2000_1_19 (ec41470_2000_1_255 p) (ec41470_2000_1_371 p r)

private theorem ec41470_2000_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_19)) (Nat.mul (nat_lit 10) ec41470_2000_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_306 p r (nat_lit 10) (ec41470_2000_1_375 p r)

private theorem ec41470_2000_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_69 (ec41470_2000_1_250 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_69 ec41470_2000_1_16 (ec41470_2000_1_250 p) (ec41470_2000_1_374 p r)

private theorem ec41470_2000_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_16) ec41470_2000_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_296 p r ec41470_2000_1_33 ec41470_2000_1_16 ec41470_2000_1_156 ec41470_2000_1_152 (ec41470_2000_1_377 p r)

private theorem ec41470_2000_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_67 (ec41470_2000_1_229 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_67 (ec41470_2000_1_78 p) (ec41470_2000_1_229 p) (ec41470_2000_1_379 p r)

private theorem ec41470_2000_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_65 (ec41470_2000_1_208 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_65 (ec41470_2000_1_93 p) (ec41470_2000_1_208 p) (ec41470_2000_1_386 p r)

private theorem ec41470_2000_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2000_1_121 ec41470_2000_1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_293 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_59 (ec41470_2000_1_198 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_59 ec41470_2000_1_12 (ec41470_2000_1_198 p) (ec41470_2000_1_394 p r)

private theorem ec41470_2000_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r) ec41470_2000_1_52 (ec41470_2000_1_173 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_291 p r ec41470_2000_1_52 (ec41470_2000_1_80 p) (ec41470_2000_1_173 p) (ec41470_2000_1_401 p r)

private theorem ec41470_2000_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2114139587521598222256452) ec41470_2000_1_121 (ec41470_2000_1_290 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2000_1_121 ec41470_2000_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_294 p r ec41470_2000_1_42 ec41470_2000_1_77 (ec41470_2000_1_127 p) (ec41470_2000_1_406 p r)

private theorem ec41470_2000_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77)) (Nat.mul (nat_lit 594) ec41470_2000_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_304 p r ec41470_2000_1_77 ec41470_2000_1_136 (nat_lit 594) (ec41470_2000_1_409 p r)

private theorem ec41470_2000_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_163 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_301 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) ec41470_2000_1_140 ec41470_2000_1_163 (ec41470_2000_1_417 p r)

private theorem ec41470_2000_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_372 p r (ec41470_2000_1_380 p r)

private theorem ec41470_2000_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_165 ec41470_2000_1_153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_458 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec41470_2000_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16)) (Nat.add ec41470_2000_1_156 ec41470_2000_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_383 p r (ec41470_2000_1_381 p r)

private theorem ec41470_2000_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2000_1_292 p r) ec41470_2000_1_12 ec41470_2000_1_147 → @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_302 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) ec41470_2000_1_12 ec41470_2000_1_212 ec41470_2000_1_147 (ec41470_2000_1_465 p r)

private theorem ec41470_2000_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_2000_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_2000_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_423 p r (ec41470_2000_1_368 p r)

private theorem ec41470_2000_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_140 ec41470_2000_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_471 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_2000_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_2000_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_2000_1_33 ec41470_2000_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_467 p r (ec41470_2000_1_400 p r)

private theorem ec41470_2000_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2000_1_292 p r) (Nat.add ec41470_2000_1_212 ec41470_2000_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2000_1_503 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec41470_2444_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_2444_1_15 p)

private theorem ec41470_2444_1_36 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_2444_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_2444_1_15 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_2444_1_15 p) → @LE.le Real Real.instLE (ec41470_2444_1_15 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_2444_1_15 p) ec41470_2444_1_11) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_2444_1_21 p ec41470_2444_1_11 ((by decide +kernel))).2

private theorem ec41470_2444_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_2444_1_43 ec41470_2444_1_10) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_2444_1_10) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_2444_1_10) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_2444_1_43 ec41470_2444_1_10 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_2444_1_95 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_97 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_9 ec41470_2444_1_93 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93

private theorem ec41470_2444_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97

private theorem ec41470_2444_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8921468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8921468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8921468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_51 (ec41470_2444_1_144 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)

private theorem ec41470_2444_1_157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_2444_1_148 p r)

private theorem ec41470_2444_1_160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_48 (ec41470_2444_1_142 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)

private theorem ec41470_2444_1_161 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_2444_1_9 ec41470_2444_1_93 (Nat.add ec41470_2444_1_32 ec41470_2444_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (nat_lit 0) (ec41470_2444_1_16 ec41470_2444_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_2444_1_98) (ec41470_2444_1_96 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_2444_1_98 ec41470_2444_1_32 ec41470_2444_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_2444_1_98 ec41470_2444_1_26 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_2444_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_18 (nat_lit 0) ec41470_2444_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_2444_1_98) (ec41470_2444_1_95 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_2444_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_2444_1_18) ec41470_2444_1_70 ec41470_2444_1_27 ec41470_2444_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_2444_1_98 ec41470_2444_1_18 ec41470_2444_1_23 (nat_lit 10000000000) (ec41470_2444_1_96 (nat_lit 1) ec41470_2444_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_2444_1_132)) (ec41470_2444_1_95 ec41470_2444_1_0 ec41470_2444_1_70 ec41470_2444_1_31 ec41470_2444_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_2444_1_70 ec41470_2444_1_18 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_2444_1_59)))

private theorem ec41470_2444_1_162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_2444_1_15 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_2444_1_70 (ec41470_2444_1_15 p) ec41470_2444_1_161 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_2444_1_163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_44 (ec41470_2444_1_140 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_44 (ec41470_2444_1_13 p r) (ec41470_2444_1_140 p) (ec41470_2444_1_160 p r)

private theorem ec41470_2444_1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_40 (ec41470_2444_1_137 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_40 (ec41470_2444_1_50 p) (ec41470_2444_1_137 p) (ec41470_2444_1_163 p r)

private theorem ec41470_2444_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_38 (ec41470_2444_1_134 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_38 ec41470_2444_1_8 (ec41470_2444_1_134 p) (ec41470_2444_1_164 p r)

private theorem ec41470_2444_1_166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r)) ec41470_2444_1_6 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_2444_1_51 ec41470_2444_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_147 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_35 (ec41470_2444_1_133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_35 ec41470_2444_1_6 (ec41470_2444_1_133 p) (ec41470_2444_1_165 p r)

private theorem ec41470_2444_1_168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_34 (ec41470_2444_1_129 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_34 ec41470_2444_1_5 (ec41470_2444_1_129 p) (ec41470_2444_1_167 p r)

private theorem ec41470_2444_1_169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_30 (ec41470_2444_1_128 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_30 ec41470_2444_1_7 (ec41470_2444_1_128 p) (ec41470_2444_1_168 p r)

private theorem ec41470_2444_1_170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_28 (ec41470_2444_1_122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_28 ec41470_2444_1_45 (ec41470_2444_1_122 p) (ec41470_2444_1_169 p r)

private theorem ec41470_2444_1_172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8921468) ec41470_2444_1_51 (ec41470_2444_1_144 p r) ec41470_2444_1_20 (ec41470_2444_1_114 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_145 p r ec41470_2444_1_20 (ec41470_2444_1_24 p) (ec41470_2444_1_114 p) (ec41470_2444_1_170 p r)

private theorem ec41470_2444_1_178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_2444_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) (Nat.add ec41470_2444_1_62 ec41470_2444_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_2444_1_148 p r) (ec41470_2444_1_49 p) ec41470_2444_1_6 ec41470_2444_1_62 ec41470_2444_1_79 (ec41470_2444_1_147 p r ec41470_2444_1_12 (ec41470_2444_1_49 p) ec41470_2444_1_94 (ec41470_2444_1_172 p r)) (ec41470_2444_1_166 p r)

private theorem ec41470_2444_1_182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_157 p r (ec41470_2444_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_2444_1_49 p) ec41470_2444_1_6) ec41470_2444_1_90 ec41470_2444_1_107 (ec41470_2444_1_146 p r ec41470_2444_1_48 (ec41470_2444_1_92 p) (ec41470_2444_1_142 p r) (ec41470_2444_1_149 p r)) (ec41470_2444_1_178 p r)

private theorem ec41470_2444_1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_2444_1_148 p r) (Nat.add ec41470_2444_1_90 ec41470_2444_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_2444_1_182 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_2444_1_89 p) (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_2444_1_41 (ec41470_2444_1_46 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 ((ec41470_2444_1_36 p).1 (ec41470_2444_1_162 p)))

private theorem ec41470_3400_1_0 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1_39 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 6)

private theorem ec41470_3400_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_3400_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).2

private theorem ec41470_3400_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).1

private theorem ec41470_3400_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).1

private theorem ec41470_3400_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_48 p r))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_48 p r))) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_48 p r)

private theorem ec41470_3400_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).2

private theorem ec41470_3400_1_68 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_53 p r).1

private theorem ec41470_3400_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1_70 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_53 p r).2

private theorem ec41470_3400_1_74 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_65 p r).1

private theorem ec41470_3400_1_75 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_70 p r).2

private theorem ec41470_3400_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (@LE.le Real Real.instLE (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_1 p)

private theorem ec41470_3400_1_98 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_75 p r).2

private theorem ec41470_3400_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_66 p).2.2

private theorem ec41470_3400_1_119 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec41470_3400_1_123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).1

private theorem ec41470_3400_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).2

private theorem ec41470_3400_1_125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_98 p r).2

private theorem ec41470_3400_1_131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_124 p).1

private theorem ec41470_3400_1_145 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec41470_3400_1_119 (nat_lit 64)

private theorem ec41470_3400_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s ec41470_3400_1_89 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_176 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1_140 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_140 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_140

private theorem ec41470_3400_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) ec41470_3400_1_89) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec41470_3400_1_89

private theorem ec41470_3400_1_184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_102 p)

private theorem ec41470_3400_1_189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_111 p)

private theorem ec41470_3400_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (ec41470_3400_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_87 p)

private theorem ec41470_3400_1_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113

private theorem ec41470_3400_1_210 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_3400_1_225 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1_233 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_171) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec41470_3400_1_171 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec41470_3400_1_171

private theorem ec41470_3400_1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec41470_3400_1_246 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_171), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 s ec41470_3400_1_171 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec41470_3400_1_171

private theorem ec41470_3400_1_250 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_171) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec41470_3400_1_171

private theorem ec41470_3400_1_256 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_171) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec41470_3400_1_171

private theorem ec41470_3400_1_264 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3400_1_171) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_171 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec41470_3400_1_171

private theorem ec41470_3400_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_31 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (ec41470_3400_1_31 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_31 p r) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_31 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_31 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (ec41470_3400_1_31 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_31 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_31 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_31 p r) → @LE.le Real Real.instLE (ec41470_3400_1_31 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_31 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_31 p r)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_184 p (ec41470_3400_1_31 p r)

private theorem ec41470_3400_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_241 p).2.2.2.2

private theorem ec41470_3400_1_347 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1_350 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1_352 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1_354 :
    @LE.le Real Real.instLE ec41470_3400_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec41470_3400_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec41470_3400_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_69 p ec41470_3400_1_84 ((by decide +kernel))).2

private theorem ec41470_3400_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec41470_3400_1_350.1

private theorem ec41470_3400_1_359 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_69 p ec41470_3400_1_91 ((by decide +kernel))).2

private theorem ec41470_3400_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1_111 p) ec41470_3400_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 107))).1

private theorem ec41470_3400_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_77 ((by decide +kernel))).2

private theorem ec41470_3400_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_94 ((by decide +kernel))).2

private theorem ec41470_3400_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_118)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_118)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_118) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_118 ((by decide +kernel))).2

private theorem ec41470_3400_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_118)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_434 p).2.1

private theorem ec41470_3400_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_432 p).2.1

private theorem ec41470_3400_1_495 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1_463 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_463 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_463

private theorem ec41470_3400_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_418 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_72 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_418 p r) → @LT.lt Real Real.instLT (ec41470_3400_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_418 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_72 p r) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_418 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_418 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_72 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_418 p r) → @LE.le Real Real.instLE (ec41470_3400_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_418 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_72 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_418 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_418 p r) → @LE.le Real Real.instLE (ec41470_3400_1_418 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_72 p r) → @LE.le Real Real.instLE (ec41470_3400_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_418 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_72 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_418 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_72 p r)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r)

private theorem ec41470_3400_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_510 p))) (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_508 p))) (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_508 p)

private theorem ec41470_3400_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_514 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1_514 p)

private theorem ec41470_3400_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_521 p).1

private theorem ec41470_3400_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_519 p).1

private theorem ec41470_3400_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_509 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (@LE.le Real Real.instLE (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_509 p)

private theorem ec41470_3400_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1_481 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3400_1_481 p) (ec41470_3400_1_63 p)

private theorem ec41470_3400_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec41470_3400_1_510 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec41470_3400_1_510 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec41470_3400_1_510 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_119 (nat_lit 8) (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec41470_3400_1_43 (ec41470_3400_1_542 p) ec41470_3400_1_43 (ec41470_3400_1_542 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) ec41470_3400_1_43 (ec41470_3400_1_542 p)

private theorem ec41470_3400_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3400_1_486 ec41470_3400_1_103) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3400_1_103) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3400_1_103) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3400_1_486 ec41470_3400_1_103 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3400_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1_16 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1_466 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1_16 p) (ec41470_3400_1_466 p) (ec41470_3400_1_124 p).2.1

private theorem ec41470_3400_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_621 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_621 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_621 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_621 p)

private theorem ec41470_3400_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_477 (ec41470_3400_1_156 p)) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_477 (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_3400_1_680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LT.lt Real Real.instLT (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)

private theorem ec41470_3400_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (@LE.le Real Real.instLE (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_657 p)

private theorem ec41470_3400_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (@LE.le Real Real.instLE (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_681 p).2

private theorem ec41470_3400_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_461 p) → @LE.le Real Real.instLE (ec41470_3400_1_461 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_405 p) → @LE.le Real Real.instLE (ec41470_3400_1_405 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_680 p).2.2.2.2

private theorem ec41470_3400_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_511 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_511 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1_511 p)).2.1 (ec41470_3400_1_400 p)

private theorem ec41470_3400_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_508 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_508 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1_508 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1_87 p) ec41470_3400_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec41470_3400_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_723 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_723 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1_723 p)

private theorem ec41470_3400_1_743 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648

private theorem ec41470_3400_1_749 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_196 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648

private theorem ec41470_3400_1_750 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 ec41470_3400_1_196 ec41470_3400_1_648 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648

private theorem ec41470_3400_1_753 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_196 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648

private theorem ec41470_3400_1_755 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_748 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_748 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_748

private theorem ec41470_3400_1_756 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_748

private theorem ec41470_3400_1_766 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_748 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1_748

private theorem ec41470_3400_1_786 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718 ec41470_3400_1_117 ec41470_3400_1_718 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718

private theorem ec41470_3400_1_787 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718

private theorem ec41470_3400_1_789 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718

private theorem ec41470_3400_1_798 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_790 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_790 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_790

private theorem ec41470_3400_1_805 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_790 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_790 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1_790

private theorem ec41470_3400_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1_468 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1_144 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_463 (ec41470_3400_1_511 p)) (ec41470_3400_1_511 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_495 (ec41470_3400_1_511 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec41470_3400_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)

private theorem ec41470_3400_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_522 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1_522 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1_55 p) (ec41470_3400_1_535 p)

private theorem ec41470_3400_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_522 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1_535 p) (ec41470_3400_1_55 p)

private theorem ec41470_3400_1_862 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788

private theorem ec41470_3400_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) ec41470_3400_1_89 (ec41470_3400_1_828 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_160 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_172 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_871 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788

private theorem ec41470_3400_1_872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_827 p) ec41470_3400_1_89 (ec41470_3400_1_827 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_160 (ec41470_3400_1_827 p)

private theorem ec41470_3400_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_182 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_827 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_827 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_172 (ec41470_3400_1_827 p)

private theorem ec41470_3400_1_876 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 ec41470_3400_1_232 ec41470_3400_1_788 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788

private theorem ec41470_3400_1_877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_827 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_827 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_182 (ec41470_3400_1_827 p)

private theorem ec41470_3400_1_878 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788

private theorem ec41470_3400_1_881 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_869

private theorem ec41470_3400_1_882 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_869 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_869 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_869 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_869

private theorem ec41470_3400_1_884 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_869 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_869

private theorem ec41470_3400_1_886 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_869 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_869 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_869

private theorem ec41470_3400_1_887 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1_869

private theorem ec41470_3400_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_536 p) (ec41470_3400_1_0 p)

private theorem ec41470_3400_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_518 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_0 p) (ec41470_3400_1_536 p)

private theorem ec41470_3400_1_891 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825

private theorem ec41470_3400_1_892 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_161 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826

private theorem ec41470_3400_1_893 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 ec41470_3400_1_175 ec41470_3400_1_825 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825

private theorem ec41470_3400_1_896 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825

private theorem ec41470_3400_1_898 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826

private theorem ec41470_3400_1_900 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_161 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826

private theorem ec41470_3400_1_902 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 ec41470_3400_1_161 ec41470_3400_1_826 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826

private theorem ec41470_3400_1_903 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825

private theorem ec41470_3400_1_904 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_890 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_890 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_890

private theorem ec41470_3400_1_905 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_897 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_897 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_897

private theorem ec41470_3400_1_906 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_897 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_897 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1_897

private theorem ec41470_3400_1_907 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_890 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_890 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1_890

private theorem ec41470_3400_1_908 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_890 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_890 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_890

private theorem ec41470_3400_1_910 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_913 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_110 ec41470_3400_1_850 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_163 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p)

private theorem ec41470_3400_1_929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) ec41470_3400_1_163 (ec41470_3400_1_855 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p)

private theorem ec41470_3400_1_931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p)

private theorem ec41470_3400_1_932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_163 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p)

private theorem ec41470_3400_1_935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_920 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_920 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_920 p)

private theorem ec41470_3400_1_936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_920 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_920 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_920 p)

private theorem ec41470_3400_1_937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_920 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_920 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_920 p)

private theorem ec41470_3400_1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_357 p).1 (ec41470_3400_1_861 p)

private theorem ec41470_3400_1_966 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1_702) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_3400_1_702 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_3400_1_625

private theorem ec41470_3400_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_198 p ec41470_3400_1_113 ((by decide +kernel))).2.1 (ec41470_3400_1_888 p)

private theorem ec41470_3400_1_977 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_140) ec41470_3400_1_298 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_869 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_140)) (Nat.mul n ec41470_3400_1_298) :=
  ec41470_3400_1_881 ec41470_3400_1_140 ec41470_3400_1_298

private theorem ec41470_3400_1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 8) (ec41470_3400_1_156 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_3400_1_638 p)

private theorem ec41470_3400_1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)

private theorem ec41470_3400_1_983 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_171 d) :=
  ec41470_3400_1_264 ec41470_3400_1_940

private theorem ec41470_3400_1_984 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940 d t :=
  ec41470_3400_1_256 ec41470_3400_1_940

private theorem ec41470_3400_1_986 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_171 d) :=
  ec41470_3400_1_250 ec41470_3400_1_940

private theorem ec41470_3400_1_989 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940 ec41470_3400_1_171 ec41470_3400_1_940 :=
  ec41470_3400_1_246 ec41470_3400_1_940

private theorem ec41470_3400_1_999 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_985 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_985 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_985

private theorem ec41470_3400_1_1000 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_985 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3400_1_985 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3400_1_985

private theorem ec41470_3400_1_1004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LT.lt Real Real.instLT (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)

private theorem ec41470_3400_1_1009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_171 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_264 (ec41470_3400_1_955 p)

private theorem ec41470_3400_1_1012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p) ec41470_3400_1_171 (ec41470_3400_1_955 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_246 (ec41470_3400_1_955 p)

private theorem ec41470_3400_1_1013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_256 (ec41470_3400_1_955 p)

private theorem ec41470_3400_1_1015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_171 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_250 (ec41470_3400_1_955 p)

private theorem ec41470_3400_1_1017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1011 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1011 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_1011 p)

private theorem ec41470_3400_1_1021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_1004 p).2.2.2.2

private theorem ec41470_3400_1_1022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1011 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1011 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_1011 p)

private theorem ec41470_3400_1_1114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_276 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)

private theorem ec41470_3400_1_1115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_276 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)

private theorem ec41470_3400_1_1119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) ec41470_3400_1_276 (ec41470_3400_1_1059 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)

private theorem ec41470_3400_1_1122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)

private theorem ec41470_3400_1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_31 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_470 p) (ec41470_3400_1_31 p r) (ec41470_3400_1_950 p) (ec41470_3400_1_125 p r).1

private theorem ec41470_3400_1_1127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_1118 p)

private theorem ec41470_3400_1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1118 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_1118 p)

private theorem ec41470_3400_1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_1118 p)

private theorem ec41470_3400_1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1118 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_1118 p)

private theorem ec41470_3400_1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_1118 p)

private theorem ec41470_3400_1_1210 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 ec41470_3400_1_109 ec41470_3400_1_494 :=
  ec41470_3400_1_743 ec41470_3400_1_109 ec41470_3400_1_59 ec41470_3400_1_494 ec41470_3400_1_750

private theorem ec41470_3400_1_1222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (ec41470_3400_1_1212 p) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1212 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_3400_1_1212 p)

private theorem ec41470_3400_1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_481 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_3400_1_360 p).1 (ec41470_3400_1_861 p)) (ec41470_3400_1_576 p)

private theorem ec41470_3400_1_1272 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718 ec41470_3400_1_49 ec41470_3400_1_333 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718 ec41470_3400_1_49 ec41470_3400_1_503 ec41470_3400_1_333 ec41470_3400_1_786

private theorem ec41470_3400_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_1037 p) ec41470_3400_1_512) (ec41470_3400_1_1037 p) Bool.false (nat_lit 1) (nat_lit 6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3400_1_1037 p) ec41470_3400_1_512 Bool.false (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3400_1_484 Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 6)))

private theorem ec41470_3400_1_1377 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 ec41470_3400_1_194 ec41470_3400_1_653 :=
  ec41470_3400_1_878 ec41470_3400_1_194 ec41470_3400_1_59 ec41470_3400_1_653 ec41470_3400_1_876

private theorem ec41470_3400_1_1397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_827 p) ec41470_3400_1_13 (ec41470_3400_1_713 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_181 (ec41470_3400_1_827 p) ec41470_3400_1_13 (ec41470_3400_1_156 p) (ec41470_3400_1_713 p) (ec41470_3400_1_872 p)

private theorem ec41470_3400_1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) ec41470_3400_1_13 (ec41470_3400_1_336 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_181 (ec41470_3400_1_828 p) ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)

private theorem ec41470_3400_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_355 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1_94) (ec41470_3400_1_102 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1_94 ((by decide +kernel))).2.1 (ec41470_3400_1_1244 p)) (ec41470_3400_1_66 p).1

private theorem ec41470_3400_1_1415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 ec41470_3400_1_93 ec41470_3400_1_487 :=
  ec41470_3400_1_898 ec41470_3400_1_93 ec41470_3400_1_503 ec41470_3400_1_487 ec41470_3400_1_902

private theorem ec41470_3400_1_1416 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 ec41470_3400_1_116 ec41470_3400_1_491 :=
  ec41470_3400_1_891 ec41470_3400_1_116 ec41470_3400_1_503 ec41470_3400_1_491 ec41470_3400_1_893

private theorem ec41470_3400_1_1441 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 ec41470_3400_1_47 ec41470_3400_1_313 :=
  ec41470_3400_1_743 ec41470_3400_1_47 ec41470_3400_1_67 ec41470_3400_1_313 ec41470_3400_1_1210

private theorem ec41470_3400_1_1446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_319 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915

private theorem ec41470_3400_1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) ec41470_3400_1_121 (ec41470_3400_1_744 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_931 p ec41470_3400_1_121 (ec41470_3400_1_180 p) (ec41470_3400_1_744 p) (ec41470_3400_1_929 p)

private theorem ec41470_3400_1_1500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_470 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_807 p) (ec41470_3400_1_470 p) Bool.false (nat_lit 2) (nat_lit 1) (ec41470_3400_1_495 (ec41470_3400_1_470 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_3400_1_950 p)

private theorem ec41470_3400_1_1514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_79 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)

private theorem ec41470_3400_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28) ec41470_3400_1_79 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)) k Bool.true → @LT.lt Real Real.instLT x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)

private theorem ec41470_3400_1_1516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p) ec41470_3400_1_79 (ec41470_3400_1_1508 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)

private theorem ec41470_3400_1_1519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_79 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)

private theorem ec41470_3400_1_1520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1517 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1517 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1517 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_1517 p)

private theorem ec41470_3400_1_1521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1517 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_1517 p)

private theorem ec41470_3400_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1517 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1_1517 p)

private theorem ec41470_3400_1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1517 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1517 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1517 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_1517 p)

private theorem ec41470_3400_1_1528 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940 ec41470_3400_1_97 ec41470_3400_1_859 :=
  ec41470_3400_1_984 ec41470_3400_1_97 ec41470_3400_1_62 ec41470_3400_1_859 ec41470_3400_1_989

private theorem ec41470_3400_1_1539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p) ec41470_3400_1_97 (ec41470_3400_1_530 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1013 p ec41470_3400_1_97 ec41470_3400_1_725 (ec41470_3400_1_530 p) (ec41470_3400_1_1012 p)

private theorem ec41470_3400_1_1572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 ec41470_3400_1_22 ec41470_3400_1_309 :=
  ec41470_3400_1_891 ec41470_3400_1_22 ec41470_3400_1_67 ec41470_3400_1_309 ec41470_3400_1_1416

private theorem ec41470_3400_1_1573 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 ec41470_3400_1_41 ec41470_3400_1_345 :=
  ec41470_3400_1_898 ec41470_3400_1_41 ec41470_3400_1_58 ec41470_3400_1_345 ec41470_3400_1_1415

private theorem ec41470_3400_1_1574 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 ec41470_3400_1_120 ec41470_3400_1_493 :=
  ec41470_3400_1_878 ec41470_3400_1_120 ec41470_3400_1_62 ec41470_3400_1_493 ec41470_3400_1_1377

private theorem ec41470_3400_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_513 p) (ec41470_3400_1_156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_514 p) (ec41470_3400_1_513 p) (ec41470_3400_1_975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_513 p) (ec41470_3400_1_514 p) (ec41470_3400_1_203 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_156 p) (ec41470_3400_1_513 p) (ec41470_3400_1_628 p))

private theorem ec41470_3400_1_1630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_286 p r).1 (ec41470_3400_1_1414 p) (ec41470_3400_1_1126 p r)

private theorem ec41470_3400_1_1643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) ec41470_3400_1_185 (ec41470_3400_1_879 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1122 p ec41470_3400_1_185 ec41470_3400_1_503 (ec41470_3400_1_879 p) (ec41470_3400_1_1119 p)

private theorem ec41470_3400_1_1652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) ec41470_3400_1_36 ec41470_3400_1_303 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_931 p ec41470_3400_1_36 (ec41470_3400_1_538 p) ec41470_3400_1_303 (ec41470_3400_1_1482 p)

private theorem ec41470_3400_1_1663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_102 p) (ec41470_3400_1_31 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_31 p r))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_286 p r).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1_1630 p r)

private theorem ec41470_3400_1_1722 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 ec41470_3400_1_12 ec41470_3400_1_318 :=
  ec41470_3400_1_878 ec41470_3400_1_12 ec41470_3400_1_58 ec41470_3400_1_318 ec41470_3400_1_1574

private theorem ec41470_3400_1_1741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 (ec41470_3400_1_955 p) ec41470_3400_1_11 ec41470_3400_1_306 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1013 p ec41470_3400_1_11 (ec41470_3400_1_180 p) ec41470_3400_1_306 (ec41470_3400_1_1539 p)

private theorem ec41470_3400_1_1743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_418 p r) (ec41470_3400_1_72 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_418 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_72 p r))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_500 p r).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_3400_1_500 p r).1 (ec41470_3400_1_1630 p r) (ec41470_3400_1_74 p r))

private theorem ec41470_3400_1_1765 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3400_1_171 ec41470_3400_1_940 ec41470_3400_1_11 ec41470_3400_1_306 :=
  ec41470_3400_1_984 ec41470_3400_1_11 ec41470_3400_1_725 ec41470_3400_1_306 ec41470_3400_1_1528

private theorem ec41470_3400_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1_638 p) ((by decide +kernel))).1 (ec41470_3400_1_1619 p)

private theorem ec41470_3400_1_1788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)

private theorem ec41470_3400_1_1790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_515 (ec41470_3400_1_1756 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)

private theorem ec41470_3400_1_1791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_515 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)

private theorem ec41470_3400_1_1792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90874012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90874012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90874012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_515 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)

private theorem ec41470_3400_1_1793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1_1789 p)

private theorem ec41470_3400_1_1815 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_232 (nat_lit 1)) :=
  ec41470_3400_1_862 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3400_1_1722

private theorem ec41470_3400_1_1822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_560 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)

private theorem ec41470_3400_1_1824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)

private theorem ec41470_3400_1_1827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)

private theorem ec41470_3400_1_1829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_560 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)

private theorem ec41470_3400_1_1835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_1831 p r)

private theorem ec41470_3400_1_1871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) ec41470_3400_1_503 ec41470_3400_1_686 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_503) (Nat.mul n ec41470_3400_1_686) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1801 p ec41470_3400_1_503 ec41470_3400_1_686

private theorem ec41470_3400_1_1877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) ec41470_3400_1_106 (ec41470_3400_1_747 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1122 p ec41470_3400_1_106 ec41470_3400_1_219 (ec41470_3400_1_747 p) (ec41470_3400_1_1643 p)

private theorem ec41470_3400_1_1891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) ec41470_3400_1_503 ec41470_3400_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_503) (Nat.mul n ec41470_3400_1_740) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1842 p r ec41470_3400_1_503 ec41470_3400_1_740

private theorem ec41470_3400_1_1939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) ec41470_3400_1_50 ec41470_3400_1_314 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1122 p ec41470_3400_1_50 (ec41470_3400_1_538 p) ec41470_3400_1_314 (ec41470_3400_1_1877 p)

private theorem ec41470_3400_1_1960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)) (ec41470_3400_1_1044 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_79 ec41470_3400_1_42) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1514 p ec41470_3400_1_42 (ec41470_3400_1_1044 p) (ec41470_3400_1_1233 p) (ec41470_3400_1_1516 p)

private theorem ec41470_3400_1_1961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p) ec41470_3400_1_42 (ec41470_3400_1_1233 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p) ec41470_3400_1_42 (ec41470_3400_1_1044 p) (ec41470_3400_1_1233 p) (ec41470_3400_1_1516 p)

private theorem ec41470_3400_1_1971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p)) ec41470_3400_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_276 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1114 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_3400_1_1939 p)

private theorem ec41470_3400_1_2017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1_79 (ec41470_3400_1_1508 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_1212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_79 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1519 p (nat_lit 1) (ec41470_3400_1_1212 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1_1961 p)

private theorem ec41470_3400_1_2029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_497 (ec41470_3400_1_1708 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_497 ec41470_3400_1_59 (ec41470_3400_1_1708 p) (ec41470_3400_1_1790 p)

private theorem ec41470_3400_1_2033 :
    @LT.lt Real Real.instLT ec41470_3400_1_527 ec41470_3400_1_227 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec41470_3400_1_117 ec41470_3400_1_718 (Nat.add ec41470_3400_1_308 ec41470_3400_1_242) ec41470_3400_1_527 ec41470_3400_1_227 (Nat.mul (nat_lit 10) ec41470_3400_1_237) (Nat.mul (nat_lit 7) ec41470_3400_1_191) (ec41470_3400_1_805 ec41470_3400_1_503 ec41470_3400_1_237 (nat_lit 10) (ec41470_3400_1_789 ec41470_3400_1_49 ec41470_3400_1_503 ec41470_3400_1_333 ec41470_3400_1_786)) (ec41470_3400_1_798 ec41470_3400_1_140 ec41470_3400_1_191 (nat_lit 7) (ec41470_3400_1_787 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3400_1_1272)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_790 ec41470_3400_1_523 ec41470_3400_1_208 ec41470_3400_1_308 ec41470_3400_1_242 (ec41470_3400_1_798 ec41470_3400_1_503 ec41470_3400_1_249 (nat_lit 100) (ec41470_3400_1_787 ec41470_3400_1_49 ec41470_3400_1_503 ec41470_3400_1_333 ec41470_3400_1_786)) (ec41470_3400_1_805 ec41470_3400_1_140 ec41470_3400_1_192 (nat_lit 70) (ec41470_3400_1_789 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3400_1_1272)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

private theorem ec41470_3400_1_2038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_516 (ec41470_3400_1_1758 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_516 ec41470_3400_1_59 (ec41470_3400_1_1758 p r) (ec41470_3400_1_1827 p r)

private theorem ec41470_3400_1_2075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_3400_1_609 p (ec41470_3400_1_723 p)) (ec41470_3400_1_948 p) (ec41470_3400_1_1034 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_693 p) (ec41470_3400_1_844 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_525 p) (ec41470_3400_1_731 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_3400_1_514 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_3400_1_844 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) (ec41470_3400_1_693 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_731 p) (ec41470_3400_1_525 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_3400_1_844 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_3400_1_860 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_3400_1_2079 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (Nat.add ec41470_3400_1_348 ec41470_3400_1_485) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (nat_lit 0) (ec41470_3400_1_132 ec41470_3400_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3400_1_911) (ec41470_3400_1_913 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_911 ec41470_3400_1_348 ec41470_3400_1_485 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_911 ec41470_3400_1_255 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_911 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3400_1_911) (ec41470_3400_1_910 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_911 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3400_1_140) ec41470_3400_1_702 ec41470_3400_1_279 ec41470_3400_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_911 ec41470_3400_1_140 ec41470_3400_1_183 (nat_lit 10000000000) (ec41470_3400_1_913 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446)) (ec41470_3400_1_910 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3400_1_702 ec41470_3400_1_140 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3400_1_625)))

private theorem ec41470_3400_1_2084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1_702) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_3400_1_702 (ec41470_3400_1_111 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_3400_1_2079

private theorem ec41470_3400_1_2085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_111 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (ec41470_3400_1_111 p) ec41470_3400_1_2079 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3400_1_2087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_434 p).1 (ec41470_3400_1_2085 p)

private theorem ec41470_3400_1_2088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_432 p).1 (ec41470_3400_1_2085 p)

private theorem ec41470_3400_1_2089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_860 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (ec41470_3400_1_2075 p)

private theorem ec41470_3400_1_2091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_483 (ec41470_3400_1_1656 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_483 ec41470_3400_1_62 (ec41470_3400_1_1656 p) (ec41470_3400_1_2029 p)

private theorem ec41470_3400_1_2094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_48 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1_48 p r) (ec41470_3400_1_829 p) (ec41470_3400_1_70 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_511 p) (ec41470_3400_1_48 p r) (ec41470_3400_1_2088 p) (ec41470_3400_1_68 p r))

private theorem ec41470_3400_1_2095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_468 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_144 p) (ec41470_3400_1_468 p) ((ec41470_3400_1_78 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_111 p) (ec41470_3400_1_1 p) (ec41470_3400_1_2085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_1 p) (ec41470_3400_1_111 p) (ec41470_3400_1_131 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) (ec41470_3400_1_811 p))

private theorem ec41470_3400_1_2096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_829 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_511 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_829 p) (ec41470_3400_1_511 p) Bool.false (nat_lit 2) (nat_lit 1) (ec41470_3400_1_813 p) ((by decide +kernel))).1 (ec41470_3400_1_2088 p)

private theorem ec41470_3400_1_2099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_835 p).1 (ec41470_3400_1_975 p) ((ec41470_3400_1_549 p).2.1 ((ec41470_3400_1_433 p).1 (ec41470_3400_1_2085 p)))

private theorem ec41470_3400_1_2102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_835 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1_2099 p)

private theorem ec41470_3400_1_2103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_505 (ec41470_3400_1_1713 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_505 ec41470_3400_1_62 (ec41470_3400_1_1713 p r) (ec41470_3400_1_2038 p r)

private theorem ec41470_3400_1_2127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_451 (ec41470_3400_1_1547 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_451 ec41470_3400_1_725 (ec41470_3400_1_1547 p) (ec41470_3400_1_2091 p)

private theorem ec41470_3400_1_2133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_465 (ec41470_3400_1_1589 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_465 ec41470_3400_1_725 (ec41470_3400_1_1589 p r) (ec41470_3400_1_2103 p r)

private theorem ec41470_3400_1_2139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1517 p) (Nat.add ec41470_3400_1_245 ec41470_3400_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_1517 p) (ec41470_3400_1_1044 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec41470_3400_1_1212 p)) ec41470_3400_1_245 ec41470_3400_1_278 (ec41470_3400_1_1519 p ec41470_3400_1_42 (ec41470_3400_1_1044 p) (ec41470_3400_1_1233 p) (ec41470_3400_1_1516 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_1517 p) (ec41470_3400_1_1212 p) ec41470_3400_1_195 (nat_lit 6) (ec41470_3400_1_1514 p (nat_lit 1) (ec41470_3400_1_1212 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1_1961 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_1212 p) (ec41470_3400_1_1037 p) Bool.false (nat_lit 1) (nat_lit 5) (ec41470_3400_1_1303 p))

private theorem ec41470_3400_1_2149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)) (ec41470_3400_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_515 ec41470_3400_1_421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1791 p ec41470_3400_1_421 (ec41470_3400_1_180 p) (ec41470_3400_1_1506 p) (ec41470_3400_1_2127 p)

private theorem ec41470_3400_1_2150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_421 (ec41470_3400_1_1506 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_421 (ec41470_3400_1_180 p) (ec41470_3400_1_1506 p) (ec41470_3400_1_2127 p)

private theorem ec41470_3400_1_2161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_443 (ec41470_3400_1_1540 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_443 (ec41470_3400_1_180 p) (ec41470_3400_1_1540 p r) (ec41470_3400_1_2133 p r)

private theorem ec41470_3400_1_2163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)) (ec41470_3400_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_560 ec41470_3400_1_443) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1822 p r ec41470_3400_1_443 (ec41470_3400_1_180 p) (ec41470_3400_1_1540 p r) (ec41470_3400_1_2133 p r)

private theorem ec41470_3400_1_2183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)

private theorem ec41470_3400_1_2208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)

private theorem ec41470_3400_1_2209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1953196044831649394388800184242807518080000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1953196044831649394388800184242807518080000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1953196044831649394388800184242807518080000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)

private theorem ec41470_3400_1_2210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)

private theorem ec41470_3400_1_2211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_2207 p r)

private theorem ec41470_3400_1_2222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_389 (ec41470_3400_1_1489 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_389 ec41470_3400_1_67 (ec41470_3400_1_1489 p) (ec41470_3400_1_2150 p)

private theorem ec41470_3400_1_2223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_140 ec41470_3400_1_1154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_140) (Nat.mul n ec41470_3400_1_1154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2220 p r ec41470_3400_1_140 ec41470_3400_1_1154

private theorem ec41470_3400_1_2224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_58 ec41470_3400_1_1271 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_58) (Nat.mul n ec41470_3400_1_1271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2220 p r ec41470_3400_1_58 ec41470_3400_1_1271

private theorem ec41470_3400_1_2228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_414 (ec41470_3400_1_1378 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_414 (ec41470_3400_1_840 p) (ec41470_3400_1_1378 p r) (ec41470_3400_1_2161 p r)

private theorem ec41470_3400_1_2229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_981 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_860 p) (ec41470_3400_1_948 p) (ec41470_3400_1_2099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (ec41470_3400_1_2075 p))) (ec41470_3400_1_1414 p)

private theorem ec41470_3400_1_2230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_981 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1_2229 p)

private theorem ec41470_3400_1_2231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_503) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_515 ec41470_3400_1_315) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1792 p ec41470_3400_1_315 ec41470_3400_1_503 (ec41470_3400_1_1355 p) (ec41470_3400_1_2222 p)

private theorem ec41470_3400_1_2232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)) ec41470_3400_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_515 ec41470_3400_1_315) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1791 p ec41470_3400_1_315 ec41470_3400_1_503 (ec41470_3400_1_1355 p) (ec41470_3400_1_2222 p)

private theorem ec41470_3400_1_2233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_315 (ec41470_3400_1_1355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_315 ec41470_3400_1_503 (ec41470_3400_1_1355 p) (ec41470_3400_1_2222 p)

private theorem ec41470_3400_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_241 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1024 p) (ec41470_3400_1_82 p) (ec41470_3400_1_2229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_82 p) (ec41470_3400_1_1024 p) (ec41470_3400_1_123 p))) (ec41470_3400_1_1244 p)

private theorem ec41470_3400_1_2235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_334 p).2.2.2.2.2.2.1 (ec41470_3400_1_2234 p)

private theorem ec41470_3400_1_2236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_368 (ec41470_3400_1_1252 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_368 ec41470_3400_1_503 (ec41470_3400_1_1252 p r) (ec41470_3400_1_2228 p r)

private theorem ec41470_3400_1_2237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_503) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_560 ec41470_3400_1_368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1829 p r ec41470_3400_1_368 ec41470_3400_1_503 (ec41470_3400_1_1252 p r) (ec41470_3400_1_2228 p r)

private theorem ec41470_3400_1_2241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)) ec41470_3400_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_560 ec41470_3400_1_368) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1822 p r ec41470_3400_1_368 ec41470_3400_1_503 (ec41470_3400_1_1252 p r) (ec41470_3400_1_2228 p r)

private theorem ec41470_3400_1_2245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_273 (ec41470_3400_1_1216 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_273 (ec41470_3400_1_543 p) (ec41470_3400_1_1216 p) (ec41470_3400_1_2233 p)

private theorem ec41470_3400_1_2246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_326 (ec41470_3400_1_1033 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_326 (ec41470_3400_1_543 p) (ec41470_3400_1_1033 p r) (ec41470_3400_1_2236 p r)

private theorem ec41470_3400_1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_164 (ec41470_3400_1_848 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_164 (ec41470_3400_1_840 p) (ec41470_3400_1_848 p) (ec41470_3400_1_2245 p)

private theorem ec41470_3400_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_235 (ec41470_3400_1_942 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_235 ec41470_3400_1_67 (ec41470_3400_1_942 p r) (ec41470_3400_1_2246 p r)

private theorem ec41470_3400_1_2252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p)) ec41470_3400_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_515 ec41470_3400_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1791 p ec41470_3400_1_85 ec41470_3400_1_58 (ec41470_3400_1_745 p) (ec41470_3400_1_2248 p)

private theorem ec41470_3400_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_85 (ec41470_3400_1_745 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_85 ec41470_3400_1_58 (ec41470_3400_1_745 p) (ec41470_3400_1_2248 p)

private theorem ec41470_3400_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_157 (ec41470_3400_1_842 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_157 (ec41470_3400_1_115 p r) (ec41470_3400_1_842 p) (ec41470_3400_1_2250 p r)

private theorem ec41470_3400_1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) ec41470_3400_1_29 ec41470_3400_1_297 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1788 p ec41470_3400_1_29 (ec41470_3400_1_538 p) ec41470_3400_1_297 (ec41470_3400_1_2253 p)

private theorem ec41470_3400_1_2258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_680 p).1 (ec41470_3400_1_2095 p) (ec41470_3400_1_2234 p)

private theorem ec41470_3400_1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_405 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_698 p).2.2.2.2.2.2.1 (ec41470_3400_1_2258 p)

private theorem ec41470_3400_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_96 (ec41470_3400_1_741 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_96 ec41470_3400_1_58 (ec41470_3400_1_741 p) (ec41470_3400_1_2256 p r)

private theorem ec41470_3400_1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r)) ec41470_3400_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_560 ec41470_3400_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1822 p r ec41470_3400_1_96 ec41470_3400_1_58 (ec41470_3400_1_741 p) (ec41470_3400_1_2256 p r)

private theorem ec41470_3400_1_2266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) ec41470_3400_1_17 ec41470_3400_1_340 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1824 p r ec41470_3400_1_17 (ec41470_3400_1_538 p) ec41470_3400_1_340 (ec41470_3400_1_2261 p r)

private theorem ec41470_3400_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_1004 p).1 (ec41470_3400_1_2258 p) ((ec41470_3400_1_685 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (Nat.add ec41470_3400_1_349 ec41470_3400_1_467) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_657 p) (nat_lit 0) ec41470_3400_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1_870 p)) (ec41470_3400_1_864 p ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_870 p) ec41470_3400_1_349 ec41470_3400_1_467 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_870 p) ec41470_3400_1_260 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_870 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) (nat_lit 0) ec41470_3400_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_870 p)) (ec41470_3400_1_874 p (nat_lit 1) (ec41470_3400_1_156 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1398 p)) (ec41470_3400_1_1619 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_870 p) (ec41470_3400_1_222 p) (ec41470_3400_1_657 p) ec41470_3400_1_239 ec41470_3400_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_870 p) (ec41470_3400_1_156 p) ec41470_3400_1_177 (nat_lit 8) (ec41470_3400_1_864 p (nat_lit 1) (ec41470_3400_1_156 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1398 p))) (ec41470_3400_1_874 p ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)) (ec41470_3400_1_979 p)))))

private theorem ec41470_3400_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_1021 p).2.2.2.2.2.2.1 (ec41470_3400_1_2268 p)

private theorem ec41470_3400_1_2272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1037 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 6))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_1212 p) (ec41470_3400_1_1037 p) Bool.false (nat_lit 1) (nat_lit 6) (ec41470_3400_1_1303 p) ((by decide +kernel))).1 (ec41470_3400_1_2268 p)

private theorem ec41470_3400_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1075 (ec41470_3400_1_2156 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1075 (ec41470_3400_1_445 p r) (ec41470_3400_1_2156 p r) (ec41470_3400_1_2184 p r)

private theorem ec41470_3400_1_2275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_115 p r) (ec41470_3400_1_840 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_667 ec41470_3400_1_762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1848 p r (ec41470_3400_1_115 p r) (ec41470_3400_1_840 p) ec41470_3400_1_667 ec41470_3400_1_762 (ec41470_3400_1_1829 p r ec41470_3400_1_157 (ec41470_3400_1_115 p r) (ec41470_3400_1_842 p) (ec41470_3400_1_2250 p r)) (ec41470_3400_1_1822 p r ec41470_3400_1_414 (ec41470_3400_1_840 p) (ec41470_3400_1_1378 p r) (ec41470_3400_1_2161 p r))

private theorem ec41470_3400_1_2277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1387 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1063 ec41470_3400_1_1387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1063 ec41470_3400_1_1387 Bool.false Bool.false (ec41470_3400_1_1846 p r ec41470_3400_1_1054 Bool.false (nat_lit 3199) (ec41470_3400_1_1840 p r (ec41470_3400_1_543 p) (ec41470_3400_1_270 p) ec41470_3400_1_704 ec41470_3400_1_801 (ec41470_3400_1_1829 p r ec41470_3400_1_326 (ec41470_3400_1_543 p) (ec41470_3400_1_1033 p r) (ec41470_3400_1_2236 p r)) (ec41470_3400_1_1842 p r (ec41470_3400_1_180 p) ec41470_3400_1_784 (nat_lit 214) (ec41470_3400_1_2163 p r)) (ec41470_3400_1_442 p)))

private theorem ec41470_3400_1_2279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_445 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_1085) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_1085 (ec41470_3400_1_445 p r) (ec41470_3400_1_2182 p r) (ec41470_3400_1_2210 p r)

private theorem ec41470_3400_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1085 (ec41470_3400_1_2182 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1085 (ec41470_3400_1_445 p r) (ec41470_3400_1_2182 p r) (ec41470_3400_1_2210 p r)

private theorem ec41470_3400_1_2281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_445 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_1085) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_1085 (ec41470_3400_1_445 p r) (ec41470_3400_1_2182 p r) (ec41470_3400_1_2210 p r)

private theorem ec41470_3400_1_2282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.mul (Nat.succ (nat_lit 2748799)) ec41470_3400_1_941) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1796 p ec41470_3400_1_941 Bool.false (nat_lit 2748799) (ec41470_3400_1_1795 p ec41470_3400_1_503 ec41470_3400_1_58 ec41470_3400_1_695 ec41470_3400_1_620 (ec41470_3400_1_2231 p) (ec41470_3400_1_2252 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))

private theorem ec41470_3400_1_2283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1789 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_543 p) ec41470_3400_1_58) (Nat.add ec41470_3400_1_677 ec41470_3400_1_620) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1802 p (ec41470_3400_1_543 p) ec41470_3400_1_58 ec41470_3400_1_677 ec41470_3400_1_620 (ec41470_3400_1_1791 p ec41470_3400_1_273 (ec41470_3400_1_543 p) (ec41470_3400_1_1216 p) (ec41470_3400_1_2233 p)) (ec41470_3400_1_2252 p)

private theorem ec41470_3400_1_2284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 4) ec41470_3400_1_43 (ec41470_3400_1_542 p) (Nat.add ec41470_3400_1_158 ec41470_3400_1_178) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_621 p) ec41470_3400_1_158 ec41470_3400_1_178 Bool.true Bool.true (ec41470_3400_1_630 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_468 p) (nat_lit 0) ec41470_3400_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_621 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4) ec41470_3400_1_43 (ec41470_3400_1_542 p) (nat_lit 1) (ec41470_3400_1_468 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec41470_3400_1_624 p)) (ec41470_3400_1_2095 p)) (ec41470_3400_1_630 p (ec41470_3400_1_468 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_92 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4) ec41470_3400_1_43 (ec41470_3400_1_542 p) (nat_lit 1) (ec41470_3400_1_468 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec41470_3400_1_624 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1_621 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_468 p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_468 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_730 p) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_468 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_405 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_730 p)) (ec41470_3400_1_698 p).1 ((ec41470_3400_1_334 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_481 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec41470_3400_1_576 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_730 p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_730 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1044 p) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_690 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1044 p)) (ec41470_3400_1_1021 p).1 ((ec41470_3400_1_685 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_827 p) (Nat.add ec41470_3400_1_402 ec41470_3400_1_469) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_657 p) (nat_lit 0) ec41470_3400_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1_880 p)) (ec41470_3400_1_875 p (nat_lit 1) (ec41470_3400_1_657 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1397 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_880 p) ec41470_3400_1_402 ec41470_3400_1_469 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_880 p) ec41470_3400_1_335 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_880 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) (nat_lit 0) ec41470_3400_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_880 p)) (ec41470_3400_1_877 p ec41470_3400_1_13 (ec41470_3400_1_156 p) (ec41470_3400_1_713 p) (ec41470_3400_1_872 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec41470_3400_1_16 p)).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_880 p) (ec41470_3400_1_222 p) (ec41470_3400_1_657 p) ec41470_3400_1_304 ec41470_3400_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_880 p) (ec41470_3400_1_156 p) ec41470_3400_1_266 (nat_lit 8) (ec41470_3400_1_875 p ec41470_3400_1_13 (ec41470_3400_1_156 p) (ec41470_3400_1_713 p) (ec41470_3400_1_872 p))) (ec41470_3400_1_877 p (nat_lit 1) (ec41470_3400_1_657 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1397 p)) (ec41470_3400_1_979 p)))))) (ec41470_3400_1_1515 p (Nat.add ec41470_3400_1_353 ec41470_3400_1_473) (ec41470_3400_1_1044 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_243 (nat_lit 0) (ec41470_3400_1_1960 p) (ec41470_3400_1_1521 p) (nat_lit 0) ((by decide +kernel)) (ec41470_3400_1_1523 p ec41470_3400_1_353 ec41470_3400_1_473 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_1517 p) ec41470_3400_1_244 Bool.true (nat_lit 5) (ec41470_3400_1_1520 p (ec41470_3400_1_1212 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_179 (nat_lit 0) (ec41470_3400_1_2017 p) (ec41470_3400_1_1522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 ec41470_3400_1_129 (ec41470_3400_1_1205 p) h))) (ec41470_3400_1_2139 p))))))))) ((by decide +kernel))

private theorem ec41470_3400_1_2285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) ec41470_3400_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_974 ec41470_3400_1_957) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_974 ec41470_3400_1_957 Bool.false Bool.false (ec41470_3400_1_1796 p ec41470_3400_1_958 Bool.false (nat_lit 3199) (ec41470_3400_1_1795 p (ec41470_3400_1_271 p) (ec41470_3400_1_538 p) ec41470_3400_1_774 ec41470_3400_1_598 (ec41470_3400_1_1800 p (ec41470_3400_1_180 p) ec41470_3400_1_738 (nat_lit 300) (ec41470_3400_1_1792 p ec41470_3400_1_421 (ec41470_3400_1_180 p) (ec41470_3400_1_1506 p) (ec41470_3400_1_2127 p))) (ec41470_3400_1_1791 p ec41470_3400_1_29 (ec41470_3400_1_538 p) ec41470_3400_1_297 (ec41470_3400_1_2253 p)) (ec41470_3400_1_439 p)))

private theorem ec41470_3400_1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Classical.byContradiction (ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p)) (ec41470_3400_1_2284 p)

private theorem ec41470_3400_1_2287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) ec41470_3400_1_1070 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1281 ec41470_3400_1_1070) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1281 ec41470_3400_1_1070 Bool.false Bool.false (ec41470_3400_1_1796 p ec41470_3400_1_1267 Bool.false (nat_lit 275199) (ec41470_3400_1_1795 p ec41470_3400_1_301 ec41470_3400_1_62 ec41470_3400_1_1010 ec41470_3400_1_782 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1_1789 p) ec41470_3400_1_146 ec41470_3400_1_59 ec41470_3400_1_647 ec41470_3400_1_802 (ec41470_3400_1_1800 p ec41470_3400_1_58 ec41470_3400_1_611 (nat_lit 10) (ec41470_3400_1_1792 p ec41470_3400_1_85 ec41470_3400_1_58 (ec41470_3400_1_745 p) (ec41470_3400_1_2248 p))) (ec41470_3400_1_1792 p ec41470_3400_1_497 ec41470_3400_1_59 (ec41470_3400_1_1708 p) (ec41470_3400_1_1790 p))) (ec41470_3400_1_1791 p ec41470_3400_1_483 ec41470_3400_1_62 (ec41470_3400_1_1656 p) (ec41470_3400_1_2029 p)) ec41470_3400_1_347))

private theorem ec41470_3400_1_2289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_62 ec41470_3400_1_301 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1049 ec41470_3400_1_822) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1838 p r ec41470_3400_1_301 ec41470_3400_1_62 ec41470_3400_1_1049 ec41470_3400_1_822 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1_1831 p r) ec41470_3400_1_146 ec41470_3400_1_59 ec41470_3400_1_673 ec41470_3400_1_837 (ec41470_3400_1_1844 p r ec41470_3400_1_58 ec41470_3400_1_652 (nat_lit 10) (ec41470_3400_1_1829 p r ec41470_3400_1_96 ec41470_3400_1_58 (ec41470_3400_1_741 p) (ec41470_3400_1_2256 p r))) (ec41470_3400_1_1829 p r ec41470_3400_1_516 ec41470_3400_1_59 (ec41470_3400_1_1758 p r) (ec41470_3400_1_1827 p r))) (ec41470_3400_1_1822 p r ec41470_3400_1_505 ec41470_3400_1_62 (ec41470_3400_1_1713 p r) (ec41470_3400_1_2038 p r))

private theorem ec41470_3400_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1049 ec41470_3400_1_822) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2289 p r ec41470_3400_1_347

private theorem ec41470_3400_1_2292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_538 p) (ec41470_3400_1_271 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_800 ec41470_3400_1_617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1838 p r (ec41470_3400_1_271 p) (ec41470_3400_1_538 p) ec41470_3400_1_800 ec41470_3400_1_617 (ec41470_3400_1_1844 p r (ec41470_3400_1_180 p) ec41470_3400_1_776 (nat_lit 300) (ec41470_3400_1_1829 p r ec41470_3400_1_443 (ec41470_3400_1_180 p) (ec41470_3400_1_1540 p r) (ec41470_3400_1_2133 p r))) (ec41470_3400_1_1822 p r ec41470_3400_1_17 (ec41470_3400_1_538 p) ec41470_3400_1_340 (ec41470_3400_1_2261 p r))

private theorem ec41470_3400_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_800 ec41470_3400_1_617) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2292 p r (ec41470_3400_1_439 p)

private theorem ec41470_3400_1_2299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_58 ec41470_3400_1_503 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_737 ec41470_3400_1_641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1838 p r ec41470_3400_1_503 ec41470_3400_1_58 ec41470_3400_1_737 ec41470_3400_1_641 (ec41470_3400_1_2237 p r) (ec41470_3400_1_2263 p r)

private theorem ec41470_3400_1_2301 :
    @LT.lt Real Real.instLT ec41470_3400_1_220 ec41470_3400_1_128 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec41470_3400_1_232 ec41470_3400_1_788 (Nat.add ec41470_3400_1_658 ec41470_3400_1_1078) ec41470_3400_1_220 ec41470_3400_1_128 (Nat.mul (nat_lit 5865) ec41470_3400_1_311) (Nat.mul (nat_lit 256) ec41470_3400_1_413) (ec41470_3400_1_887 ec41470_3400_1_140 ec41470_3400_1_311 (nat_lit 5865) (ec41470_3400_1_871 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3400_1_1722)) (ec41470_3400_1_881 ec41470_3400_1_62 ec41470_3400_1_413 (nat_lit 256) (ec41470_3400_1_862 ec41470_3400_1_120 ec41470_3400_1_62 ec41470_3400_1_493 ec41470_3400_1_1377)) (nat_lit 499) ((by decide +kernel)) (ec41470_3400_1_882 ec41470_3400_1_658 ec41470_3400_1_1078 Bool.true Bool.true (ec41470_3400_1_886 ec41470_3400_1_615 Bool.true (nat_lit 12799) (ec41470_3400_1_884 ec41470_3400_1_209 ec41470_3400_1_143 ec41470_3400_1_372 ec41470_3400_1_422 (ec41470_3400_1_977 (nat_lit 69) ec41470_3400_1_1815) (ec41470_3400_1_887 ec41470_3400_1_58 ec41470_3400_1_382 (nat_lit 100) (ec41470_3400_1_871 ec41470_3400_1_12 ec41470_3400_1_58 ec41470_3400_1_318 ec41470_3400_1_1574)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec41470_3400_1_161 ec41470_3400_1_826 (Nat.add ec41470_3400_1_594 ec41470_3400_1_604) ec41470_3400_1_209 ec41470_3400_1_143 (Nat.mul (nat_lit 69) ec41470_3400_1_274) (Nat.mul (nat_lit 100) ec41470_3400_1_342) (ec41470_3400_1_906 ec41470_3400_1_140 ec41470_3400_1_274 (nat_lit 69) (ec41470_3400_1_900 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3400_1_1573)) (ec41470_3400_1_905 ec41470_3400_1_58 ec41470_3400_1_342 (nat_lit 100) (ec41470_3400_1_892 ec41470_3400_1_41 ec41470_3400_1_58 ec41470_3400_1_345 ec41470_3400_1_1415)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_897 ec41470_3400_1_594 ec41470_3400_1_604 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_897 ec41470_3400_1_209 ec41470_3400_1_523 ec41470_3400_1_299 ec41470_3400_1_428 (ec41470_3400_1_905 ec41470_3400_1_140 ec41470_3400_1_257 (nat_lit 69) (ec41470_3400_1_892 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3400_1_1573)) (ec41470_3400_1_906 ec41470_3400_1_503 ec41470_3400_1_369 (nat_lit 100) (ec41470_3400_1_900 ec41470_3400_1_93 ec41470_3400_1_503 ec41470_3400_1_487 ec41470_3400_1_902)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_897 ec41470_3400_1_563 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_897 ec41470_3400_1_503 ec41470_3400_1_58 ec41470_3400_1_366 ec41470_3400_1_328 (ec41470_3400_1_892 ec41470_3400_1_93 ec41470_3400_1_503 ec41470_3400_1_487 ec41470_3400_1_902) (ec41470_3400_1_900 ec41470_3400_1_41 ec41470_3400_1_58 ec41470_3400_1_345 ec41470_3400_1_1415) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec41470_3400_1_882 ec41470_3400_1_701 ec41470_3400_1_851 Bool.true Bool.false (ec41470_3400_1_886 ec41470_3400_1_668 Bool.true (nat_lit 99) (ec41470_3400_1_884 ec41470_3400_1_207 ec41470_3400_1_141 ec41470_3400_1_371 ec41470_3400_1_471 (ec41470_3400_1_977 (nat_lit 20493) ec41470_3400_1_1815) (ec41470_3400_1_887 ec41470_3400_1_59 ec41470_3400_1_450 (nat_lit 1280) (ec41470_3400_1_871 ec41470_3400_1_194 ec41470_3400_1_59 ec41470_3400_1_653 ec41470_3400_1_876)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec41470_3400_1_196 ec41470_3400_1_648 (Nat.add ec41470_3400_1_601 ec41470_3400_1_635) ec41470_3400_1_207 ec41470_3400_1_141 (Nat.mul (nat_lit 20493) ec41470_3400_1_281) (Nat.mul (nat_lit 1280) ec41470_3400_1_365) (ec41470_3400_1_766 ec41470_3400_1_140 ec41470_3400_1_281 (nat_lit 20493) (ec41470_3400_1_749 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3400_1_1441)) (ec41470_3400_1_756 ec41470_3400_1_59 ec41470_3400_1_365 (nat_lit 1280) (ec41470_3400_1_753 ec41470_3400_1_109 ec41470_3400_1_59 ec41470_3400_1_494 ec41470_3400_1_750)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_748 ec41470_3400_1_601 ec41470_3400_1_635 Bool.true Bool.false (ec41470_3400_1_755 ec41470_3400_1_554 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_748 ec41470_3400_1_207 ec41470_3400_1_130 ec41470_3400_1_292 ec41470_3400_1_361 (ec41470_3400_1_756 ec41470_3400_1_140 ec41470_3400_1_253 (nat_lit 20493) (ec41470_3400_1_753 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3400_1_1441)) (ec41470_3400_1_766 ec41470_3400_1_67 ec41470_3400_1_324 (nat_lit 12800) (ec41470_3400_1_749 ec41470_3400_1_47 ec41470_3400_1_67 ec41470_3400_1_313 ec41470_3400_1_1210)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec41470_3400_1_175 ec41470_3400_1_825 (Nat.add ec41470_3400_1_633 ec41470_3400_1_655) ec41470_3400_1_207 ec41470_3400_1_130 (Nat.mul (nat_lit 20493) ec41470_3400_1_262) (Nat.mul (nat_lit 12800) ec41470_3400_1_294) (ec41470_3400_1_907 ec41470_3400_1_140 ec41470_3400_1_262 (nat_lit 20493) (ec41470_3400_1_896 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3400_1_1572)) (ec41470_3400_1_904 ec41470_3400_1_67 ec41470_3400_1_294 (nat_lit 12800) (ec41470_3400_1_903 ec41470_3400_1_22 ec41470_3400_1_67 ec41470_3400_1_309 ec41470_3400_1_1416)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_890 ec41470_3400_1_633 ec41470_3400_1_655 Bool.true Bool.false (ec41470_3400_1_908 ec41470_3400_1_591 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_890 ec41470_3400_1_209 ec41470_3400_1_523 ec41470_3400_1_332 ec41470_3400_1_416 (ec41470_3400_1_904 ec41470_3400_1_140 ec41470_3400_1_277 (nat_lit 69) (ec41470_3400_1_903 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3400_1_1572)) (ec41470_3400_1_907 ec41470_3400_1_503 ec41470_3400_1_384 (nat_lit 100) (ec41470_3400_1_896 ec41470_3400_1_116 ec41470_3400_1_503 ec41470_3400_1_491 ec41470_3400_1_893)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec41470_3400_1_908 ec41470_3400_1_610 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec41470_3400_1_890 ec41470_3400_1_533 ec41470_3400_1_149 ec41470_3400_1_412 ec41470_3400_1_379 (ec41470_3400_1_904 ec41470_3400_1_503 ec41470_3400_1_383 (nat_lit 594) (ec41470_3400_1_903 ec41470_3400_1_116 ec41470_3400_1_503 ec41470_3400_1_491 ec41470_3400_1_893)) (ec41470_3400_1_907 ec41470_3400_1_67 ec41470_3400_1_307 (nat_lit 256) (ec41470_3400_1_896 ec41470_3400_1_22 ec41470_3400_1_67 ec41470_3400_1_309 ec41470_3400_1_1416)) ec41470_3400_1_358)))))) (ec41470_3400_1_755 ec41470_3400_1_595 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_748 ec41470_3400_1_142 ec41470_3400_1_59 ec41470_3400_1_395 ec41470_3400_1_370 (ec41470_3400_1_756 ec41470_3400_1_67 ec41470_3400_1_341 (nat_lit 10) (ec41470_3400_1_753 ec41470_3400_1_47 ec41470_3400_1_67 ec41470_3400_1_313 ec41470_3400_1_1210)) (ec41470_3400_1_749 ec41470_3400_1_109 ec41470_3400_1_59 ec41470_3400_1_494 ec41470_3400_1_750) ec41470_3400_1_210)))))) (ec41470_3400_1_886 ec41470_3400_1_838 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_869 ec41470_3400_1_301 ec41470_3400_1_62 ec41470_3400_1_671 ec41470_3400_1_407 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_3400_1_869 ec41470_3400_1_146 ec41470_3400_1_59 ec41470_3400_1_427 ec41470_3400_1_449 (ec41470_3400_1_881 ec41470_3400_1_58 ec41470_3400_1_386 (nat_lit 10) (ec41470_3400_1_862 ec41470_3400_1_12 ec41470_3400_1_58 ec41470_3400_1_318 ec41470_3400_1_1574)) (ec41470_3400_1_862 ec41470_3400_1_194 ec41470_3400_1_59 ec41470_3400_1_653 ec41470_3400_1_876)) (ec41470_3400_1_871 ec41470_3400_1_120 ec41470_3400_1_62 ec41470_3400_1_493 ec41470_3400_1_1377) ec41470_3400_1_347))))

private theorem ec41470_3400_1_2303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_737 ec41470_3400_1_641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2299 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3400_1_2305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3400_1_533 ec41470_3400_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_765 ec41470_3400_1_717) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1848 p r ec41470_3400_1_533 ec41470_3400_1_149 ec41470_3400_1_765 ec41470_3400_1_717 (ec41470_3400_1_1844 p r ec41470_3400_1_503 ec41470_3400_1_737 (nat_lit 594) (ec41470_3400_1_2237 p r)) (ec41470_3400_1_1842 p r ec41470_3400_1_67 ec41470_3400_1_697 (nat_lit 256) (ec41470_3400_1_1822 p r ec41470_3400_1_235 ec41470_3400_1_67 (ec41470_3400_1_942 p r) (ec41470_3400_1_2246 p r)))

private theorem ec41470_3400_1_2307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_765 ec41470_3400_1_717) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2305 p r ec41470_3400_1_358

private theorem ec41470_3400_1_2309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_115 p r) ec41470_3400_1_524) (Nat.add ec41470_3400_1_672 ec41470_3400_1_754) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1847 p r (ec41470_3400_1_115 p r) ec41470_3400_1_524 ec41470_3400_1_672 ec41470_3400_1_754 (ec41470_3400_1_1822 p r ec41470_3400_1_157 (ec41470_3400_1_115 p r) (ec41470_3400_1_842 p) (ec41470_3400_1_2250 p r)) (ec41470_3400_1_1891 p r (nat_lit 8) (ec41470_3400_1_2241 p r))

private theorem ec41470_3400_1_2314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ (nat_lit 275199)) ec41470_3400_1_1306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1846 p r ec41470_3400_1_1306 Bool.false (nat_lit 275199) (ec41470_3400_1_2290 p r)

private theorem ec41470_3400_1_2316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3400_1_995) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1846 p r ec41470_3400_1_995 Bool.false (nat_lit 3199) (ec41470_3400_1_2294 p r)

private theorem ec41470_3400_1_2317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1_209 ec41470_3400_1_523 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_590 ec41470_3400_1_706) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1794 p ec41470_3400_1_209 ec41470_3400_1_523 ec41470_3400_1_590 ec41470_3400_1_706 (ec41470_3400_1_1800 p ec41470_3400_1_140 ec41470_3400_1_555 (nat_lit 69) (ec41470_3400_1_1792 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90874012)) (ec41470_3400_1_2257 p))) (ec41470_3400_1_1871 p (nat_lit 100) (ec41470_3400_1_2232 p))

private theorem ec41470_3400_1_2318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_590 ec41470_3400_1_706) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2317 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_3400_1_2319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2226 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2244 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2226 ec41470_3400_1_2244) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_2226 ec41470_3400_1_2244

private theorem ec41470_3400_1_2320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2244 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2226 ec41470_3400_1_2244) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2319 p r Bool.true

private theorem ec41470_3400_1_2321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2244 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2226 ec41470_3400_1_2244) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2320 p r Bool.true

private theorem ec41470_3400_1_2322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ (nat_lit 2748799)) ec41470_3400_1_968) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1846 p r ec41470_3400_1_968 Bool.false (nat_lit 2748799) (ec41470_3400_1_2303 p r)

private theorem ec41470_3400_1_2324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ (nat_lit 10749)) ec41470_3400_1_1029) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1846 p r ec41470_3400_1_1029 Bool.false (nat_lit 10749) (ec41470_3400_1_2307 p r)

private theorem ec41470_3400_1_2327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_1831 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_543 p) ec41470_3400_1_58) (Nat.add ec41470_3400_1_708 ec41470_3400_1_641) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1847 p r (ec41470_3400_1_543 p) ec41470_3400_1_58 ec41470_3400_1_708 ec41470_3400_1_641 (ec41470_3400_1_1822 p r ec41470_3400_1_326 (ec41470_3400_1_543 p) (ec41470_3400_1_1033 p r) (ec41470_3400_1_2236 p r)) (ec41470_3400_1_2263 p r)

private theorem ec41470_3400_1_2328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1517 p) (Nat.add ec41470_3400_1_325 ec41470_3400_1_473) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1523 p ec41470_3400_1_325 ec41470_3400_1_473 Bool.true Bool.false (ec41470_3400_1_1520 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1044 p) (nat_lit 0) ec41470_3400_1_243 (ec41470_3400_1_1521 p) (ec41470_3400_1_1960 p) (ec41470_3400_1_2268 p)) (ec41470_3400_1_2139 p)

private theorem ec41470_3400_1_2330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_988 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1016 ec41470_3400_1_988) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1016 ec41470_3400_1_988 Bool.false Bool.false (ec41470_3400_1_2316 p r)

private theorem ec41470_3400_1_2331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_667 ec41470_3400_1_762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2275 p r (ec41470_3400_1_2094 p r)

private theorem ec41470_3400_1_2333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.mul (Nat.succ (nat_lit 91086)) ec41470_3400_1_947) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1796 p ec41470_3400_1_947 Bool.true (nat_lit 91086) (ec41470_3400_1_2318 p)

private theorem ec41470_3400_1_2334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_985 (Nat.add ec41470_3400_1_312 ec41470_3400_1_429) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_985 ec41470_3400_1_220 ec41470_3400_1_128 ec41470_3400_1_312 ec41470_3400_1_429 (ec41470_3400_1_999 ec41470_3400_1_140 ec41470_3400_1_259 (nat_lit 5865) (ec41470_3400_1_983 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3400_1_1765)) (ec41470_3400_1_1000 ec41470_3400_1_62 ec41470_3400_1_387 (nat_lit 256) (ec41470_3400_1_986 ec41470_3400_1_97 ec41470_3400_1_62 ec41470_3400_1_859 ec41470_3400_1_989)) ec41470_3400_1_2301

private theorem ec41470_3400_1_2335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_985 ec41470_3400_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_985 (Nat.add ec41470_3400_1_588 ec41470_3400_1_600) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_985 ec41470_3400_1_588 ec41470_3400_1_600 Bool.true Bool.false ec41470_3400_1_2334

private theorem ec41470_3400_1_2337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1046 ec41470_3400_1_1569) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1046 ec41470_3400_1_1569 Bool.false Bool.false (ec41470_3400_1_2324 p r)

private theorem ec41470_3400_1_2338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3400_1_1003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1846 p r ec41470_3400_1_1003 Bool.false (nat_lit 3199) (ec41470_3400_1_2331 p r)

private theorem ec41470_3400_1_2340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1_209 ec41470_3400_1_523 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_622 ec41470_3400_1_763) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1845 p r ec41470_3400_1_209 ec41470_3400_1_523 ec41470_3400_1_622 ec41470_3400_1_763 (ec41470_3400_1_1844 p r ec41470_3400_1_140 ec41470_3400_1_596 (nat_lit 69) (ec41470_3400_1_1829 p r (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_3400_1_2266 p r))) (ec41470_3400_1_1891 p r (nat_lit 100) (ec41470_3400_1_2241 p r))

private theorem ec41470_3400_1_2343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_622 ec41470_3400_1_763) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2340 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_3400_1_2344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1194 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1025 ec41470_3400_1_1194) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1025 ec41470_3400_1_1194 Bool.false Bool.true (ec41470_3400_1_2338 p r)

private theorem ec41470_3400_1_2346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3400_1_985 (Nat.add ec41470_3400_1_588 ec41470_3400_1_600) (Bool.or Bool.true Bool.false) :=
  ec41470_3400_1_2335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_985 ec41470_3400_1_559 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_985 ec41470_3400_1_62 ec41470_3400_1_725 ec41470_3400_1_391 ec41470_3400_1_296 (ec41470_3400_1_983 ec41470_3400_1_97 ec41470_3400_1_62 ec41470_3400_1_859 ec41470_3400_1_989) (ec41470_3400_1_986 ec41470_3400_1_11 ec41470_3400_1_725 ec41470_3400_1_306 ec41470_3400_1_1528) ec41470_3400_1_966))

private theorem ec41470_3400_1_2350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ (nat_lit 91086)) ec41470_3400_1_972) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1846 p r ec41470_3400_1_972 Bool.true (nat_lit 91086) (ec41470_3400_1_2343 p r)

private theorem ec41470_3400_1_2352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1212 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1515 p (Nat.add ec41470_3400_1_325 ec41470_3400_1_473) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1212 p) (nat_lit 0) ec41470_3400_1_179 (ec41470_3400_1_1522 p) (ec41470_3400_1_2017 p) (nat_lit 5) ((by decide +kernel)) (ec41470_3400_1_2328 p)

private theorem ec41470_3400_1_2353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_148 p r) ec41470_3400_1_1129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_445 p r) (ec41470_3400_1_148 p r)) (Nat.add ec41470_3400_1_1495 ec41470_3400_1_1129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2190 p r (ec41470_3400_1_445 p r) (ec41470_3400_1_148 p r) ec41470_3400_1_1495 ec41470_3400_1_1129 (ec41470_3400_1_2186 p r ec41470_3400_1_1075 (ec41470_3400_1_445 p r) (ec41470_3400_1_2156 p r) (ec41470_3400_1_2184 p r))

private theorem ec41470_3400_1_2354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_374 p r) ec41470_3400_1_1653 → @Eq Real (ec41470_3400_1_445 p r) (ec41470_3400_1_374 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1494 ec41470_3400_1_1653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_445 p r) (ec41470_3400_1_374 p r) ec41470_3400_1_1494 ec41470_3400_1_1653 (ec41470_3400_1_2187 p r ec41470_3400_1_1075 (ec41470_3400_1_445 p r) (ec41470_3400_1_2156 p r) (ec41470_3400_1_2184 p r))

private theorem ec41470_3400_1_2356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_148 p r) ec41470_3400_1_1133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_445 p r) (ec41470_3400_1_148 p r)) (Nat.add ec41470_3400_1_1501 ec41470_3400_1_1133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2212 p r (ec41470_3400_1_445 p r) (ec41470_3400_1_148 p r) ec41470_3400_1_1501 ec41470_3400_1_1133 (ec41470_3400_1_2279 p r)

private theorem ec41470_3400_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_374 p r) ec41470_3400_1_1673 → @Eq Real (ec41470_3400_1_445 p r) (ec41470_3400_1_374 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1502 ec41470_3400_1_1673) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2211 p r (ec41470_3400_1_445 p r) (ec41470_3400_1_374 p r) ec41470_3400_1_1502 ec41470_3400_1_1673 (ec41470_3400_1_2281 p r)

private theorem ec41470_3400_1_2358 :
    @LT.lt Real Real.instLT ec41470_3400_1_220 ec41470_3400_1_752 :=
  ec41470_3400_1_233 ec41470_3400_1_940 ec41470_3400_1_885 ec41470_3400_1_220 ec41470_3400_1_752 ec41470_3400_1_323 ec41470_3400_1_393 (ec41470_3400_1_1000 ec41470_3400_1_140 ec41470_3400_1_231 (nat_lit 5865) (ec41470_3400_1_986 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3400_1_1765)) (ec41470_3400_1_999 ec41470_3400_1_725 ec41470_3400_1_322 (nat_lit 256) (ec41470_3400_1_983 ec41470_3400_1_11 ec41470_3400_1_725 ec41470_3400_1_306 ec41470_3400_1_1528)) (nat_lit 0) ((by decide +kernel)) ec41470_3400_1_2346

private theorem ec41470_3400_1_2360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1011 p) (Nat.add ec41470_3400_1_312 ec41470_3400_1_429) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_1011 p) ec41470_3400_1_220 ec41470_3400_1_752 ec41470_3400_1_312 ec41470_3400_1_429 (ec41470_3400_1_1022 p ec41470_3400_1_140 ec41470_3400_1_259 (nat_lit 5865) (ec41470_3400_1_1009 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3400_1_1741 p))) (ec41470_3400_1_1017 p ec41470_3400_1_725 ec41470_3400_1_387 (nat_lit 256) (ec41470_3400_1_1015 p ec41470_3400_1_97 ec41470_3400_1_725 (ec41470_3400_1_530 p) (ec41470_3400_1_1012 p))) ec41470_3400_1_2358

private theorem ec41470_3400_1_2361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1011 p) ec41470_3400_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1011 p) (Nat.add ec41470_3400_1_588 ec41470_3400_1_600) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_1011 p) ec41470_3400_1_588 ec41470_3400_1_600 Bool.true Bool.false (ec41470_3400_1_2360 p)

private theorem ec41470_3400_1_2365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_840 p) (ec41470_3400_1_607 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_643 ec41470_3400_1_924) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1797 p (ec41470_3400_1_840 p) (ec41470_3400_1_607 p) ec41470_3400_1_643 ec41470_3400_1_924 (ec41470_3400_1_1792 p ec41470_3400_1_164 (ec41470_3400_1_840 p) (ec41470_3400_1_848 p) (ec41470_3400_1_2245 p)) (ec41470_3400_1_2283 p)

private theorem ec41470_3400_1_2367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_840 p) (ec41470_3400_1_607 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_768 ec41470_3400_1_964) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1840 p r (ec41470_3400_1_840 p) (ec41470_3400_1_607 p) ec41470_3400_1_768 ec41470_3400_1_964 (ec41470_3400_1_1829 p r ec41470_3400_1_414 (ec41470_3400_1_840 p) (ec41470_3400_1_1378 p r) (ec41470_3400_1_2161 p r)) (ec41470_3400_1_2327 p r)

private theorem ec41470_3400_1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_1065) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_1065 ec41470_3400_1_57 (ec41470_3400_1_2152 p r) (ec41470_3400_1_2274 p r)

private theorem ec41470_3400_1_2370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1065 (ec41470_3400_1_2152 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1065 ec41470_3400_1_57 (ec41470_3400_1_2152 p r) (ec41470_3400_1_2274 p r)

private theorem ec41470_3400_1_2377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_840 p) ec41470_3400_1_524) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_585 ec41470_3400_1_961) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1793 p (ec41470_3400_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_840 p) ec41470_3400_1_524) ec41470_3400_1_585 ec41470_3400_1_961 (ec41470_3400_1_1792 p ec41470_3400_1_29 (ec41470_3400_1_538 p) ec41470_3400_1_297 (ec41470_3400_1_2253 p)) (ec41470_3400_1_1802 p (ec41470_3400_1_840 p) ec41470_3400_1_524 ec41470_3400_1_645 ec41470_3400_1_715 (ec41470_3400_1_1791 p ec41470_3400_1_164 (ec41470_3400_1_840 p) (ec41470_3400_1_848 p) (ec41470_3400_1_2245 p)) (ec41470_3400_1_1871 p (nat_lit 8) (ec41470_3400_1_2232 p)))

private theorem ec41470_3400_1_2379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1281 ec41470_3400_1_1070) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2287 p (ec41470_3400_1_1796 p ec41470_3400_1_1058 Bool.false (nat_lit 275199) (ec41470_3400_1_1795 p ec41470_3400_1_142 ec41470_3400_1_59 ec41470_3400_1_729 ec41470_3400_1_794 (ec41470_3400_1_1800 p ec41470_3400_1_67 ec41470_3400_1_716 (nat_lit 10) (ec41470_3400_1_1792 p ec41470_3400_1_389 ec41470_3400_1_67 (ec41470_3400_1_1489 p) (ec41470_3400_1_2150 p))) (ec41470_3400_1_1791 p ec41470_3400_1_497 ec41470_3400_1_59 (ec41470_3400_1_1708 p) (ec41470_3400_1_1790 p)) ec41470_3400_1_210))

private theorem ec41470_3400_1_2382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1081 ec41470_3400_1_1090) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1081 ec41470_3400_1_1090 Bool.false Bool.false (ec41470_3400_1_1846 p r ec41470_3400_1_1068 Bool.false (nat_lit 275199) (ec41470_3400_1_1838 p r ec41470_3400_1_142 ec41470_3400_1_59 ec41470_3400_1_703 ec41470_3400_1_833 (ec41470_3400_1_1844 p r ec41470_3400_1_67 ec41470_3400_1_691 (nat_lit 10) (ec41470_3400_1_1829 p r ec41470_3400_1_235 ec41470_3400_1_67 (ec41470_3400_1_942 p r) (ec41470_3400_1_2246 p r))) (ec41470_3400_1_1822 p r ec41470_3400_1_516 ec41470_3400_1_59 (ec41470_3400_1_1758 p r) (ec41470_3400_1_1827 p r)) ec41470_3400_1_210)) (ec41470_3400_1_1846 p r ec41470_3400_1_1073 Bool.false (nat_lit 275199) (ec41470_3400_1_1848 p r ec41470_3400_1_725 (ec41470_3400_1_180 p) ec41470_3400_1_791 ec41470_3400_1_784 (ec41470_3400_1_1829 p r ec41470_3400_1_465 ec41470_3400_1_725 (ec41470_3400_1_1589 p r) (ec41470_3400_1_2103 p r)) (ec41470_3400_1_2163 p r) (ec41470_3400_1_2084 p)))

private theorem ec41470_3400_1_2383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_1074) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_1074 ec41470_3400_1_57 (ec41470_3400_1_2159 p r) (ec41470_3400_1_2280 p r)

private theorem ec41470_3400_1_2384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1074 (ec41470_3400_1_2159 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1074 ec41470_3400_1_57 (ec41470_3400_1_2159 p r) (ec41470_3400_1_2280 p r)

private theorem ec41470_3400_1_2385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_1074) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_1074 ec41470_3400_1_57 (ec41470_3400_1_2159 p r) (ec41470_3400_1_2280 p r)

private theorem ec41470_3400_1_2386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_2355

private theorem ec41470_3400_1_2390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_510 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2386 p r (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_2391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_510 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2390 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r))

private theorem ec41470_3400_1_2392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_510 p) ec41470_3400_1_1350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ n) (Nat.add ky ec41470_3400_1_1350)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2391 p r ec41470_3400_1_1350

private theorem ec41470_3400_1_2393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_510 p) ec41470_3400_1_1350 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r))) (Nat.mul (nat_lit 256) ec41470_3400_1_1287) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1287) ec41470_3400_1_1350)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2392 p r (Nat.mul (nat_lit 256) ec41470_3400_1_1287)

private theorem ec41470_3400_1_2394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1117 ec41470_3400_1_1317) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1117 ec41470_3400_1_1317 Bool.false Bool.false (ec41470_3400_1_1846 p r ec41470_3400_1_1098 Bool.false (nat_lit 275199) (ec41470_3400_1_1838 p r ec41470_3400_1_62 ec41470_3400_1_725 ec41470_3400_1_818 ec41470_3400_1_793 (ec41470_3400_1_1829 p r ec41470_3400_1_505 ec41470_3400_1_62 (ec41470_3400_1_1713 p r) (ec41470_3400_1_2038 p r)) (ec41470_3400_1_1822 p r ec41470_3400_1_465 ec41470_3400_1_725 (ec41470_3400_1_1589 p r) (ec41470_3400_1_2103 p r)) ec41470_3400_1_966)) (ec41470_3400_1_2314 p r)

private theorem ec41470_3400_1_2397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_2359

private theorem ec41470_3400_1_2401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1497 ec41470_3400_1_1554) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1497 ec41470_3400_1_1554 Bool.false Bool.false (ec41470_3400_1_2382 p r)

private theorem ec41470_3400_1_2402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_510 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2397 p r (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_2403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_643 ec41470_3400_1_924) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2365 p (ec41470_3400_1_2096 p)

private theorem ec41470_3400_1_2404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_510 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2402 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p))

private theorem ec41470_3400_1_2406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_768 ec41470_3400_1_964) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2367 p r (ec41470_3400_1_2096 p)

private theorem ec41470_3400_1_2407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1011 p) (Nat.add ec41470_3400_1_588 ec41470_3400_1_600) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2361 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_1011 p) ec41470_3400_1_559 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_1011 p) ec41470_3400_1_725 (ec41470_3400_1_180 p) ec41470_3400_1_391 ec41470_3400_1_296 (ec41470_3400_1_1009 p ec41470_3400_1_97 ec41470_3400_1_725 (ec41470_3400_1_530 p) (ec41470_3400_1_1012 p)) (ec41470_3400_1_1015 p ec41470_3400_1_11 (ec41470_3400_1_180 p) ec41470_3400_1_306 (ec41470_3400_1_1539 p)) (ec41470_3400_1_2084 p)))

private theorem ec41470_3400_1_2408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_510 p) ec41470_3400_1_1369 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ n) (Nat.add ky ec41470_3400_1_1369)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2404 p r ec41470_3400_1_1369

private theorem ec41470_3400_1_2409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_510 p) ec41470_3400_1_1369 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p))) (Nat.mul (nat_lit 256) ec41470_3400_1_1314) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1314) ec41470_3400_1_1369)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2408 p r (Nat.mul (nat_lit 256) ec41470_3400_1_1314)

private theorem ec41470_3400_1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3400_1_1102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1796 p ec41470_3400_1_1102 Bool.false (nat_lit 3199) (ec41470_3400_1_2403 p)

private theorem ec41470_3400_1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3400_1_1219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1846 p r ec41470_3400_1_1219 Bool.false (nat_lit 3199) (ec41470_3400_1_2406 p r)

private theorem ec41470_3400_1_2413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_538 p) (ec41470_3400_1_151 p r ec41470_3400_1_524) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_612 ec41470_3400_1_1002) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1848 p r (ec41470_3400_1_538 p) (ec41470_3400_1_151 p r ec41470_3400_1_524) ec41470_3400_1_612 ec41470_3400_1_1002 (ec41470_3400_1_1829 p r ec41470_3400_1_17 (ec41470_3400_1_538 p) ec41470_3400_1_340 (ec41470_3400_1_2261 p r)) (ec41470_3400_1_2309 p r)

private theorem ec41470_3400_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) ec41470_3400_1_1157 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1146 ec41470_3400_1_1157) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1146 ec41470_3400_1_1157 Bool.false Bool.false (ec41470_3400_1_2410 p)

private theorem ec41470_3400_1_2416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1_220 (ec41470_3400_1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_233 (ec41470_3400_1_955 p) ec41470_3400_1_885 ec41470_3400_1_220 (ec41470_3400_1_282 p) ec41470_3400_1_323 ec41470_3400_1_393 (ec41470_3400_1_1017 p ec41470_3400_1_140 ec41470_3400_1_231 (nat_lit 5865) (ec41470_3400_1_1015 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3400_1_1741 p))) (ec41470_3400_1_1022 p (ec41470_3400_1_180 p) ec41470_3400_1_322 (nat_lit 256) (ec41470_3400_1_1009 p ec41470_3400_1_11 (ec41470_3400_1_180 p) ec41470_3400_1_306 (ec41470_3400_1_1539 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_3400_1_2407 p)

private theorem ec41470_3400_1_2418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1235 ec41470_3400_1_1204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1235 ec41470_3400_1_1204 Bool.false Bool.false (ec41470_3400_1_2411 p r)

private theorem ec41470_3400_1_2419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_637 ec41470_3400_1_953) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_637 ec41470_3400_1_953 Bool.true Bool.true (ec41470_3400_1_1796 p ec41470_3400_1_579 Bool.true (nat_lit 6285002) (ec41470_3400_1_1794 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_1789 p)) (ec41470_3400_1_1791 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90874012)) (ec41470_3400_1_2257 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_3400_1_2333 p)

private theorem ec41470_3400_1_2420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_920 p) (Nat.add ec41470_3400_1_293 ec41470_3400_1_406) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_920 p) ec41470_3400_1_220 (ec41470_3400_1_282 p) ec41470_3400_1_293 ec41470_3400_1_406 (ec41470_3400_1_937 p ec41470_3400_1_140 ec41470_3400_1_240 (nat_lit 5865) (ec41470_3400_1_932 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_3400_1_1652 p))) (ec41470_3400_1_935 p (ec41470_3400_1_180 p) ec41470_3400_1_398 (nat_lit 256) (ec41470_3400_1_926 p ec41470_3400_1_121 (ec41470_3400_1_180 p) (ec41470_3400_1_744 p) (ec41470_3400_1_929 p))) (ec41470_3400_1_2416 p)

private theorem ec41470_3400_1_2423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_920 p) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_3400_1_581) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_936 p ec41470_3400_1_581 Bool.true (nat_lit 299) (ec41470_3400_1_2420 p)

private theorem ec41470_3400_1_2424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_920 p) ec41470_3400_1_632 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_920 p) (Nat.add ec41470_3400_1_636 ec41470_3400_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_920 p) ec41470_3400_1_636 ec41470_3400_1_632 Bool.true Bool.false (ec41470_3400_1_2423 p)

private theorem ec41470_3400_1_2426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_920 p) (Nat.add ec41470_3400_1_636 ec41470_3400_1_632) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2424 p (ec41470_3400_1_936 p ec41470_3400_1_584 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_920 p) (ec41470_3400_1_271 p) (ec41470_3400_1_538 p) ec41470_3400_1_409 ec41470_3400_1_310 (ec41470_3400_1_937 p (ec41470_3400_1_180 p) ec41470_3400_1_380 (nat_lit 300) (ec41470_3400_1_932 p ec41470_3400_1_121 (ec41470_3400_1_180 p) (ec41470_3400_1_744 p) (ec41470_3400_1_929 p))) (ec41470_3400_1_926 p ec41470_3400_1_36 (ec41470_3400_1_538 p) ec41470_3400_1_303 (ec41470_3400_1_1482 p)) (ec41470_3400_1_439 p)))

private theorem ec41470_3400_1_2428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_974 ec41470_3400_1_957) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2285 p (ec41470_3400_1_2282 p)

private theorem ec41470_3400_1_2430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1_217 (ec41470_3400_1_571 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec41470_3400_1_163 (ec41470_3400_1_855 p) (Nat.add ec41470_3400_1_636 ec41470_3400_1_632) ec41470_3400_1_217 (ec41470_3400_1_571 p) (Nat.mul (nat_lit 439875) ec41470_3400_1_263) (Nat.mul (nat_lit 64) ec41470_3400_1_327) (ec41470_3400_1_935 p ec41470_3400_1_140 ec41470_3400_1_263 (nat_lit 439875) (ec41470_3400_1_926 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_3400_1_1652 p))) (ec41470_3400_1_937 p (ec41470_3400_1_538 p) ec41470_3400_1_327 (nat_lit 64) (ec41470_3400_1_932 p ec41470_3400_1_36 (ec41470_3400_1_538 p) ec41470_3400_1_303 (ec41470_3400_1_1482 p))) (nat_lit 3) ((by decide +kernel)) (ec41470_3400_1_2426 p)

private theorem ec41470_3400_1_2435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_656 ec41470_3400_1_990) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_656 ec41470_3400_1_990 Bool.true Bool.true (ec41470_3400_1_1846 p r ec41470_3400_1_626 Bool.true (nat_lit 6285002) (ec41470_3400_1_1845 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_1831 p r)) (ec41470_3400_1_1822 p r (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_3400_1_2266 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_3400_1_2350 p r)

private theorem ec41470_3400_1_2436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1071 ec41470_3400_1_1532) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1071 ec41470_3400_1_1532 Bool.false Bool.false (ec41470_3400_1_1796 p ec41470_3400_1_1062 Bool.false (nat_lit 275199) (ec41470_3400_1_1795 p ec41470_3400_1_62 ec41470_3400_1_725 ec41470_3400_1_778 ec41470_3400_1_761 (ec41470_3400_1_1792 p ec41470_3400_1_483 ec41470_3400_1_62 (ec41470_3400_1_1656 p) (ec41470_3400_1_2029 p)) (ec41470_3400_1_1791 p ec41470_3400_1_451 ec41470_3400_1_725 (ec41470_3400_1_1547 p) (ec41470_3400_1_2091 p)) ec41470_3400_1_966)) (ec41470_3400_1_2379 p)

private theorem ec41470_3400_1_2437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_602 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_1061) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_1061 (ec41470_3400_1_602 p r) (ec41470_3400_1_2146 p r) (ec41470_3400_1_2370 p r)

private theorem ec41470_3400_1_2438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_602 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_1061) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_1061 (ec41470_3400_1_602 p r) (ec41470_3400_1_2146 p r) (ec41470_3400_1_2370 p r)

private theorem ec41470_3400_1_2439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1061 (ec41470_3400_1_2146 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1061 (ec41470_3400_1_602 p r) (ec41470_3400_1_2146 p r) (ec41470_3400_1_2370 p r)

private theorem ec41470_3400_1_2440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) ec41470_3400_1_1666 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1703 ec41470_3400_1_1666) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1703 ec41470_3400_1_1666 Bool.false Bool.false (ec41470_3400_1_2436 p)

private theorem ec41470_3400_1_2443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.add ec41470_3400_1_381 ec41470_3400_1_426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1143 p ec41470_3400_1_217 (ec41470_3400_1_571 p) ec41470_3400_1_381 ec41470_3400_1_426 (ec41470_3400_1_1140 p ec41470_3400_1_140 ec41470_3400_1_343 (nat_lit 439875) (ec41470_3400_1_1115 p (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_3400_1_1939 p))) (ec41470_3400_1_1137 p (ec41470_3400_1_538 p) ec41470_3400_1_397 (nat_lit 64) (ec41470_3400_1_1114 p ec41470_3400_1_50 (ec41470_3400_1_538 p) ec41470_3400_1_314 (ec41470_3400_1_1877 p))) (ec41470_3400_1_2430 p)

private theorem ec41470_3400_1_2444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1016 ec41470_3400_1_988) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2330 p r (ec41470_3400_1_2322 p r)

private theorem ec41470_3400_1_2446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_3400_1_613) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1127 p ec41470_3400_1_613 Bool.true (nat_lit 9) (ec41470_3400_1_2443 p)

private theorem ec41470_3400_1_2448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_602 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_1066) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_1066 (ec41470_3400_1_602 p r) (ec41470_3400_1_2154 p r) (ec41470_3400_1_2384 p r)

private theorem ec41470_3400_1_2449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_602 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_1066) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_1066 (ec41470_3400_1_602 p r) (ec41470_3400_1_2154 p r) (ec41470_3400_1_2384 p r)

private theorem ec41470_3400_1_2450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1066 (ec41470_3400_1_2154 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1066 (ec41470_3400_1_602 p r) (ec41470_3400_1_2154 p r) (ec41470_3400_1_2384 p r)

private theorem ec41470_3400_1_2451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) ec41470_3400_1_438 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.add ec41470_3400_1_654 ec41470_3400_1_438) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1144 p ec41470_3400_1_654 ec41470_3400_1_438 Bool.true Bool.true (ec41470_3400_1_2446 p)

private theorem ec41470_3400_1_2453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.add ec41470_3400_1_654 ec41470_3400_1_438) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2451 p (ec41470_3400_1_1127 p ec41470_3400_1_375 Bool.true (nat_lit 4370077) (ec41470_3400_1_1143 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_1118 p)) (ec41470_3400_1_1971 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec41470_3400_1_2455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_541 p r) ec41470_3400_1_1655 → @Eq Real (ec41470_3400_1_602 p r) (ec41470_3400_1_541 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1479 ec41470_3400_1_1655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_602 p r) (ec41470_3400_1_541 p r) ec41470_3400_1_1479 ec41470_3400_1_1655 (ec41470_3400_1_2437 p r)

private theorem ec41470_3400_1_2456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_541 p r) ec41470_3400_1_1665 → @Eq Real (ec41470_3400_1_602 p r) (ec41470_3400_1_541 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1493 ec41470_3400_1_1665) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2211 p r (ec41470_3400_1_602 p r) (ec41470_3400_1_541 p r) ec41470_3400_1_1493 ec41470_3400_1_1665 (ec41470_3400_1_2448 p r)

private theorem ec41470_3400_1_2461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1118 p) (Nat.add ec41470_3400_1_899 ec41470_3400_1_832) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1144 p ec41470_3400_1_899 ec41470_3400_1_832 Bool.true Bool.true (ec41470_3400_1_1144 p ec41470_3400_1_490 ec41470_3400_1_700 Bool.false Bool.true (ec41470_3400_1_1127 p ec41470_3400_1_459 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_1118 p) ec41470_3400_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_431 (nat_lit 0) (ec41470_3400_1_1115 p ec41470_3400_1_106 ec41470_3400_1_219 (ec41470_3400_1_747 p) (ec41470_3400_1_1643 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1_1118 p)) ec41470_3400_1_354)) (ec41470_3400_1_1127 p ec41470_3400_1_665 Bool.true (nat_lit 4095) (ec41470_3400_1_1143 p ec41470_3400_1_527 ec41470_3400_1_227 ec41470_3400_1_482 ec41470_3400_1_377 (ec41470_3400_1_1140 p ec41470_3400_1_503 ec41470_3400_1_446 (nat_lit 10) (ec41470_3400_1_1115 p ec41470_3400_1_185 ec41470_3400_1_503 (ec41470_3400_1_879 p) (ec41470_3400_1_1119 p))) (ec41470_3400_1_1137 p ec41470_3400_1_140 ec41470_3400_1_331 (nat_lit 7) (ec41470_3400_1_1971 p)) ec41470_3400_1_2033))) (ec41470_3400_1_2453 p)

private theorem ec41470_3400_1_2463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1048 (ec41470_3400_1_2144 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1048 (ec41470_3400_1_498 p) (ec41470_3400_1_2144 p r) (ec41470_3400_1_2439 p r)

private theorem ec41470_3400_1_2465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1032 ec41470_3400_1_1155) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1032 ec41470_3400_1_1155 Bool.false Bool.true (ec41470_3400_1_1796 p ec41470_3400_1_1014 Bool.false (nat_lit 10749) (ec41470_3400_1_1793 p ec41470_3400_1_533 ec41470_3400_1_149 ec41470_3400_1_711 ec41470_3400_1_739 (ec41470_3400_1_1800 p ec41470_3400_1_503 ec41470_3400_1_695 (nat_lit 594) (ec41470_3400_1_2231 p)) (ec41470_3400_1_1801 p ec41470_3400_1_67 ec41470_3400_1_707 (nat_lit 256) (ec41470_3400_1_1791 p ec41470_3400_1_389 ec41470_3400_1_67 (ec41470_3400_1_1489 p) (ec41470_3400_1_2150 p))) ec41470_3400_1_358)) (ec41470_3400_1_2419 p)

private theorem ec41470_3400_1_2467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1046 ec41470_3400_1_1569) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2337 p r (ec41470_3400_1_2394 p r)

private theorem ec41470_3400_1_2468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_1056) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_1056 (ec41470_3400_1_498 p) (ec41470_3400_1_2148 p r) (ec41470_3400_1_2450 p r)

private theorem ec41470_3400_1_2469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1056 (ec41470_3400_1_2148 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1056 (ec41470_3400_1_498 p) (ec41470_3400_1_2148 p r) (ec41470_3400_1_2450 p r)

private theorem ec41470_3400_1_2472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1_660 (ec41470_3400_1_538 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec41470_3400_1_276 (ec41470_3400_1_1059 p) (Nat.add ec41470_3400_1_899 ec41470_3400_1_832) ec41470_3400_1_660 (ec41470_3400_1_538 p) (Nat.add ec41470_3400_1_419 ec41470_3400_1_476) (ec41470_3400_1_290 ec41470_3400_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1_1118 p) ec41470_3400_1_219 ec41470_3400_1_531 ec41470_3400_1_419 ec41470_3400_1_476 (ec41470_3400_1_1114 p ec41470_3400_1_106 ec41470_3400_1_219 (ec41470_3400_1_747 p) (ec41470_3400_1_1643 p)) (ec41470_3400_1_1137 p ec41470_3400_1_503 ec41470_3400_1_460 (nat_lit 64) (ec41470_3400_1_1114 p ec41470_3400_1_185 ec41470_3400_1_503 (ec41470_3400_1_879 p) (ec41470_3400_1_1119 p)))) (ec41470_3400_1_1115 p ec41470_3400_1_50 (ec41470_3400_1_538 p) ec41470_3400_1_314 (ec41470_3400_1_1877 p)) (nat_lit 639) ((by decide +kernel)) (ec41470_3400_1_2461 p)

private theorem ec41470_3400_1_2473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) ec41470_3400_1_1542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1491 ec41470_3400_1_1542) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1491 ec41470_3400_1_1542 Bool.true Bool.false (ec41470_3400_1_2465 p)

private theorem ec41470_3400_1_2474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1019 ec41470_3400_1_1344) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1019 ec41470_3400_1_1344 Bool.false Bool.false (ec41470_3400_1_1796 p ec41470_3400_1_992 Bool.false (nat_lit 3199) (ec41470_3400_1_1797 p (ec41470_3400_1_543 p) (ec41470_3400_1_270 p) ec41470_3400_1_676 ec41470_3400_1_769 (ec41470_3400_1_1792 p ec41470_3400_1_273 (ec41470_3400_1_543 p) (ec41470_3400_1_1216 p) (ec41470_3400_1_2233 p)) (ec41470_3400_1_1801 p (ec41470_3400_1_180 p) ec41470_3400_1_735 (nat_lit 214) (ec41470_3400_1_2149 p)) (ec41470_3400_1_442 p))) (ec41470_3400_1_2428 p)

private theorem ec41470_3400_1_2475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1733 ec41470_3400_1_1865) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1733 ec41470_3400_1_1865 Bool.false Bool.false (ec41470_3400_1_2467 p r)

private theorem ec41470_3400_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3400_1_510 p) ec41470_3400_1_214 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3400_1_510 p) ec41470_3400_1_214) (ec41470_3400_1_538 p) ec41470_3400_1_660 (ec41470_3400_1_145 (ec41470_3400_1_510 p) ec41470_3400_1_140 (ec41470_3400_1_2087 p)) (ec41470_3400_1_2472 p)

private theorem ec41470_3400_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1_214 (ec41470_3400_1_510 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_3400_1_510 p) ec41470_3400_1_214 (ec41470_3400_1_2480 p)

private theorem ec41470_3400_1_2485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1063 ec41470_3400_1_1387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2277 p r (ec41470_3400_1_2444 p r)

private theorem ec41470_3400_1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_58 ec41470_3400_1_1271 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_498 p) ec41470_3400_1_58) (Nat.add ec41470_3400_1_1486 ec41470_3400_1_1271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2212 p r (ec41470_3400_1_498 p) ec41470_3400_1_58 ec41470_3400_1_1486 ec41470_3400_1_1271 (ec41470_3400_1_2468 p r)

private theorem ec41470_3400_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_1226 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_1040) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_1040 (ec41470_3400_1_1226 p) (ec41470_3400_1_2135 p r) (ec41470_3400_1_2463 p r)

private theorem ec41470_3400_1_2492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1040 (ec41470_3400_1_2135 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1040 (ec41470_3400_1_1226 p) (ec41470_3400_1_2135 p r) (ec41470_3400_1_2463 p r)

private theorem ec41470_3400_1_2493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_1226 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_1040) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_1040 (ec41470_3400_1_1226 p) (ec41470_3400_1_2135 p r) (ec41470_3400_1_2463 p r)

private theorem ec41470_3400_1_2494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1025 ec41470_3400_1_1194) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2344 p r (ec41470_3400_1_2435 p r)

private theorem ec41470_3400_1_2496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1577 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1503 ec41470_3400_1_1577) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1503 ec41470_3400_1_1577 Bool.true Bool.false (ec41470_3400_1_2494 p r)

private theorem ec41470_3400_1_2498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1052 (ec41470_3400_1_2142 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1052 (ec41470_3400_1_1226 p) (ec41470_3400_1_2142 p r) (ec41470_3400_1_2469 p r)

private theorem ec41470_3400_1_2499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_1226 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_1052) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_1052 (ec41470_3400_1_1226 p) (ec41470_3400_1_2142 p r) (ec41470_3400_1_2469 p r)

private theorem ec41470_3400_1_2500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_1226 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_1052) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_1052 (ec41470_3400_1_1226 p) (ec41470_3400_1_2142 p r) (ec41470_3400_1_2469 p r)

private theorem ec41470_3400_1_2503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_602 p r) ec41470_3400_1_1476 → @LT.lt Real Real.instLT (ec41470_3400_1_1226 p) (ec41470_3400_1_602 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1467 ec41470_3400_1_1476) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2195 p r (ec41470_3400_1_1226 p) (ec41470_3400_1_602 p r) ec41470_3400_1_1467 ec41470_3400_1_1476 (ec41470_3400_1_2491 p r)

private theorem ec41470_3400_1_2507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_602 p r) ec41470_3400_1_1492 → @LT.lt Real Real.instLT (ec41470_3400_1_1226 p) (ec41470_3400_1_602 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1480 ec41470_3400_1_1492) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2216 p r (ec41470_3400_1_1226 p) (ec41470_3400_1_602 p r) ec41470_3400_1_1480 ec41470_3400_1_1492 (ec41470_3400_1_2499 p r)

private theorem ec41470_3400_1_2509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1027 (ec41470_3400_1_2130 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1027 (ec41470_3400_1_814 p) (ec41470_3400_1_2130 p r) (ec41470_3400_1_2492 p r)

private theorem ec41470_3400_1_2511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1041 (ec41470_3400_1_2136 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1041 (ec41470_3400_1_814 p) (ec41470_3400_1_2136 p r) (ec41470_3400_1_2498 p r)

private theorem ec41470_3400_1_2512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_814 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_1041) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_1041 (ec41470_3400_1_814 p) (ec41470_3400_1_2136 p r) (ec41470_3400_1_2498 p r)

private theorem ec41470_3400_1_2522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1007 (ec41470_3400_1_2128 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1007 (ec41470_3400_1_180 p) (ec41470_3400_1_2128 p r) (ec41470_3400_1_2509 p r)

private theorem ec41470_3400_1_2523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_575 p) ec41470_3400_1_1701 → @Eq Real (ec41470_3400_1_814 p) (ec41470_3400_1_575 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1471 ec41470_3400_1_1701) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2211 p r (ec41470_3400_1_814 p) (ec41470_3400_1_575 p) ec41470_3400_1_1471 ec41470_3400_1_1701 (ec41470_3400_1_2512 p r)

private theorem ec41470_3400_1_2524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1026 (ec41470_3400_1_2132 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1026 (ec41470_3400_1_180 p) (ec41470_3400_1_2132 p r) (ec41470_3400_1_2511 p r)

private theorem ec41470_3400_1_2534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_993 (ec41470_3400_1_2121 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_993 (ec41470_3400_1_543 p) (ec41470_3400_1_2121 p r) (ec41470_3400_1_2522 p r)

private theorem ec41470_3400_1_2535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_543 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_993) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_993 (ec41470_3400_1_543 p) (ec41470_3400_1_2121 p r) (ec41470_3400_1_2522 p r)

private theorem ec41470_3400_1_2540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_543 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_1008) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_1008 (ec41470_3400_1_543 p) (ec41470_3400_1_2129 p r) (ec41470_3400_1_2524 p r)

private theorem ec41470_3400_1_2541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_1008 (ec41470_3400_1_2129 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_1008 (ec41470_3400_1_543 p) (ec41470_3400_1_2129 p r) (ec41470_3400_1_2524 p r)

private theorem ec41470_3400_1_2543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_115 p r) ec41470_3400_1_1436 → @LT.lt Real Real.instLT (ec41470_3400_1_543 p) (ec41470_3400_1_115 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1443 ec41470_3400_1_1436) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2195 p r (ec41470_3400_1_543 p) (ec41470_3400_1_115 p r) ec41470_3400_1_1443 ec41470_3400_1_1436 (ec41470_3400_1_2535 p r)

private theorem ec41470_3400_1_2548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_115 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_980) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_980 (ec41470_3400_1_115 p r) (ec41470_3400_1_2118 p r) (ec41470_3400_1_2534 p r)

private theorem ec41470_3400_1_2549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_980 (ec41470_3400_1_2118 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_980 (ec41470_3400_1_115 p r) (ec41470_3400_1_2118 p r) (ec41470_3400_1_2534 p r)

private theorem ec41470_3400_1_2551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_543 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1_1460) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2217 p r (ec41470_3400_1_543 p) ec41470_3400_1_1460 (nat_lit 65536) (ec41470_3400_1_2540 p r)

private theorem ec41470_3400_1_2554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_994 (ec41470_3400_1_2125 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_994 (ec41470_3400_1_187 p) (ec41470_3400_1_2125 p r) (ec41470_3400_1_2541 p r)

private theorem ec41470_3400_1_2555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_994) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_994 (ec41470_3400_1_187 p) (ec41470_3400_1_2125 p r) (ec41470_3400_1_2541 p r)

private theorem ec41470_3400_1_2556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_994) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_994 (ec41470_3400_1_187 p) (ec41470_3400_1_2125 p r) (ec41470_3400_1_2541 p r)

private theorem ec41470_3400_1_2557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1491 ec41470_3400_1_1542) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_2473 p (ec41470_3400_1_2474 p)

private theorem ec41470_3400_1_2558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1_1226 p) (ec41470_3400_1_602 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1467 ec41470_3400_1_1476) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2503 p r (ec41470_3400_1_2438 p r)

private theorem ec41470_3400_1_2563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) ec41470_3400_1_1949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1789 p) (Nat.add ec41470_3400_1_1855 ec41470_3400_1_1949) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_1799 p ec41470_3400_1_1855 ec41470_3400_1_1949 Bool.true Bool.false (ec41470_3400_1_2557 p)

private theorem ec41470_3400_1_2564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_644 p) ec41470_3400_1_1567 → @LT.lt Real Real.instLT (ec41470_3400_1_574 p) (ec41470_3400_1_644 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1465 ec41470_3400_1_1567) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2216 p r (ec41470_3400_1_574 p) (ec41470_3400_1_644 p) ec41470_3400_1_1465 ec41470_3400_1_1567 (ec41470_3400_1_2551 p r)

private theorem ec41470_3400_1_2565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_973 (ec41470_3400_1_2113 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_973 (ec41470_3400_1_187 p) (ec41470_3400_1_2113 p r) (ec41470_3400_1_2549 p r)

private theorem ec41470_3400_1_2566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_973) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_973 (ec41470_3400_1_187 p) (ec41470_3400_1_2113 p r) (ec41470_3400_1_2549 p r)

private theorem ec41470_3400_1_2567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_973) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_973 (ec41470_3400_1_187 p) (ec41470_3400_1_2113 p r) (ec41470_3400_1_2549 p r)

private theorem ec41470_3400_1_2569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1_1226 p) (ec41470_3400_1_602 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1480 ec41470_3400_1_1492) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2507 p r (ec41470_3400_1_2449 p r)

private theorem ec41470_3400_1_2570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_104 p r) ec41470_3400_1_1250 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_187 p) (ec41470_3400_1_104 p r)) (Nat.add ec41470_3400_1_1449 ec41470_3400_1_1250) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2212 p r (ec41470_3400_1_187 p) (ec41470_3400_1_104 p r) ec41470_3400_1_1449 ec41470_3400_1_1250 (ec41470_3400_1_2556 p r)

private theorem ec41470_3400_1_2574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_978 (ec41470_3400_1_2117 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_978 (ec41470_3400_1_956 p) (ec41470_3400_1_2117 p r) (ec41470_3400_1_2554 p r)

private theorem ec41470_3400_1_2575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_956 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_978) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_978 (ec41470_3400_1_956 p) (ec41470_3400_1_2117 p r) (ec41470_3400_1_2554 p r)

private theorem ec41470_3400_1_2576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_956 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_978) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_978 (ec41470_3400_1_956 p) (ec41470_3400_1_2117 p r) (ec41470_3400_1_2554 p r)

private theorem ec41470_3400_1_2577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_104 p r) ec41470_3400_1_1238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_187 p) (ec41470_3400_1_104 p r)) (Nat.add ec41470_3400_1_1428 ec41470_3400_1_1238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2190 p r (ec41470_3400_1_187 p) (ec41470_3400_1_104 p r) ec41470_3400_1_1428 ec41470_3400_1_1238 (ec41470_3400_1_2566 p r)

private theorem ec41470_3400_1_2581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_959 (ec41470_3400_1_2107 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_959 (ec41470_3400_1_956 p) (ec41470_3400_1_2107 p r) (ec41470_3400_1_2565 p r)

private theorem ec41470_3400_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_956 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_959) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_959 (ec41470_3400_1_956 p) (ec41470_3400_1_2107 p r) (ec41470_3400_1_2565 p r)

private theorem ec41470_3400_1_2586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1503 ec41470_3400_1_1577) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2496 p r (ec41470_3400_1_2485 p r)

private theorem ec41470_3400_1_2587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_187 p)) ec41470_3400_1_1447 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_956 p) (ec41470_3400_1_187 p))) (Nat.add ec41470_3400_1_1442 ec41470_3400_1_1447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2215 p r (ec41470_3400_1_956 p) (ec41470_3400_1_187 p) ec41470_3400_1_1442 ec41470_3400_1_1447 (ec41470_3400_1_2576 p r)

private theorem ec41470_3400_1_2590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) ec41470_3400_1_1978 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_1831 p r) (Nat.add ec41470_3400_1_1881 ec41470_3400_1_1978) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_1835 p r ec41470_3400_1_1881 ec41470_3400_1_1978 Bool.true Bool.false (ec41470_3400_1_2586 p r)

private theorem ec41470_3400_1_2595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_1035 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_967) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_967 (ec41470_3400_1_1035 p) (ec41470_3400_1_2110 p r) (ec41470_3400_1_2574 p r)

private theorem ec41470_3400_1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_967 (ec41470_3400_1_2110 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_967 (ec41470_3400_1_1035 p) (ec41470_3400_1_2110 p r) (ec41470_3400_1_2574 p r)

private theorem ec41470_3400_1_2598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_187 p)) ec41470_3400_1_1425 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_956 p) (ec41470_3400_1_187 p))) (Nat.add ec41470_3400_1_1420 ec41470_3400_1_1425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2192 p r (ec41470_3400_1_956 p) (ec41470_3400_1_187 p) ec41470_3400_1_1420 ec41470_3400_1_1425 (ec41470_3400_1_2582 p r)

private theorem ec41470_3400_1_2600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_1035 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_949) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_949 (ec41470_3400_1_1035 p) (ec41470_3400_1_2098 p r) (ec41470_3400_1_2581 p r)

private theorem ec41470_3400_1_2601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_949 (ec41470_3400_1_2098 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_949 (ec41470_3400_1_1035 p) (ec41470_3400_1_2098 p r) (ec41470_3400_1_2581 p r)

private theorem ec41470_3400_1_2608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_960 (ec41470_3400_1_2106 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_960 (ec41470_3400_1_548 p) (ec41470_3400_1_2106 p r) (ec41470_3400_1_2596 p r)

private theorem ec41470_3400_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_945 (ec41470_3400_1_2090 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_945 (ec41470_3400_1_548 p) (ec41470_3400_1_2090 p r) (ec41470_3400_1_2601 p r)

private theorem ec41470_3400_1_2620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_952) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_952 (ec41470_3400_1_71 p) (ec41470_3400_1_2100 p r) (ec41470_3400_1_2608 p r)

private theorem ec41470_3400_1_2621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_952 (ec41470_3400_1_2100 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_952 (ec41470_3400_1_71 p) (ec41470_3400_1_2100 p r) (ec41470_3400_1_2608 p r)

private theorem ec41470_3400_1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_928) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_928 (ec41470_3400_1_71 p) (ec41470_3400_1_2083 p r) (ec41470_3400_1_2612 p r)

private theorem ec41470_3400_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_928 (ec41470_3400_1_2083 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_928 (ec41470_3400_1_71 p) (ec41470_3400_1_2083 p r) (ec41470_3400_1_2612 p r)

private theorem ec41470_3400_1_2630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_946 (ec41470_3400_1_2092 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_946 (ec41470_3400_1_883 p) (ec41470_3400_1_2092 p r) (ec41470_3400_1_2621 p r)

private theorem ec41470_3400_1_2631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_883 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_946 (ec41470_3400_1_883 p) (ec41470_3400_1_2092 p r) (ec41470_3400_1_2621 p r)

private theorem ec41470_3400_1_2632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_946 (ec41470_3400_1_883 p) (ec41470_3400_1_2092 p r) (ec41470_3400_1_2621 p r)

private theorem ec41470_3400_1_2633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_918 (ec41470_3400_1_2074 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_918 (ec41470_3400_1_883 p) (ec41470_3400_1_2074 p r) (ec41470_3400_1_2625 p r)

private theorem ec41470_3400_1_2640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_956 p) ec41470_3400_1_1444 → @Eq Real (ec41470_3400_1_956 p) (ec41470_3400_1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1410 ec41470_3400_1_1444) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r (ec41470_3400_1_883 p) (ec41470_3400_1_956 p) ec41470_3400_1_1410 ec41470_3400_1_1444 (ec41470_3400_1_2631 p r)

private theorem ec41470_3400_1_2642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_923) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_923 (ec41470_3400_1_56 p) (ec41470_3400_1_2086 p r) (ec41470_3400_1_2630 p r)

private theorem ec41470_3400_1_2643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_923 (ec41470_3400_1_2086 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_923 (ec41470_3400_1_56 p) (ec41470_3400_1_2086 p r) (ec41470_3400_1_2630 p r)

private theorem ec41470_3400_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_912 (ec41470_3400_1_2070 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_912 (ec41470_3400_1_56 p) (ec41470_3400_1_2070 p r) (ec41470_3400_1_2633 p r)

private theorem ec41470_3400_1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_894 (ec41470_3400_1_2059 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_894 (ec41470_3400_1_504 p) (ec41470_3400_1_2059 p r) (ec41470_3400_1_2647 p r)

private theorem ec41470_3400_1_2659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_917 (ec41470_3400_1_2077 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_917 (ec41470_3400_1_504 p) (ec41470_3400_1_2077 p r) (ec41470_3400_1_2643 p r)

private theorem ec41470_3400_1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_865 (ec41470_3400_1_2052 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_865 (ec41470_3400_1_508 p) (ec41470_3400_1_2052 p r) (ec41470_3400_1_2656 p r)

private theorem ec41470_3400_1_2673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_914 (ec41470_3400_1_2071 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_914 (ec41470_3400_1_508 p) (ec41470_3400_1_2071 p r) (ec41470_3400_1_2659 p r)

private theorem ec41470_3400_1_2675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_508 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_914) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_914 (ec41470_3400_1_508 p) (ec41470_3400_1_2071 p r) (ec41470_3400_1_2659 p r)

private theorem ec41470_3400_1_2684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_200 ec41470_3400_1_1169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_508 p) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1386 ec41470_3400_1_1169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2212 p r (ec41470_3400_1_508 p) ec41470_3400_1_200 ec41470_3400_1_1386 ec41470_3400_1_1169 (ec41470_3400_1_2675 p r)

private theorem ec41470_3400_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_854 (ec41470_3400_1_2045 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_854 (ec41470_3400_1_556 p) (ec41470_3400_1_2045 p r) (ec41470_3400_1_2670 p r)

private theorem ec41470_3400_1_2691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_901 (ec41470_3400_1_2064 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_901 (ec41470_3400_1_556 p) (ec41470_3400_1_2064 p r) (ec41470_3400_1_2673 p r)

private theorem ec41470_3400_1_2692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_556 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_901) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_901 (ec41470_3400_1_556 p) (ec41470_3400_1_2064 p r) (ec41470_3400_1_2673 p r)

private theorem ec41470_3400_1_2705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_841 (ec41470_3400_1_2037 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_841 (ec41470_3400_1_510 p) (ec41470_3400_1_2037 p r) (ec41470_3400_1_2687 p r)

private theorem ec41470_3400_1_2706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_841) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_841 (ec41470_3400_1_510 p) (ec41470_3400_1_2037 p r) (ec41470_3400_1_2687 p r)

private theorem ec41470_3400_1_2708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_56 p) ec41470_3400_1_1402 → @LE.le Real Real.instLE (ec41470_3400_1_556 p) (ec41470_3400_1_56 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1372 ec41470_3400_1_1402) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2213 p r (ec41470_3400_1_556 p) (ec41470_3400_1_56 p) ec41470_3400_1_1372 ec41470_3400_1_1402 (ec41470_3400_1_2692 p r)

private theorem ec41470_3400_1_2713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1_543 p) (ec41470_3400_1_115 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1443 ec41470_3400_1_1436) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2543 p r (ec41470_3400_1_2548 p r)

private theorem ec41470_3400_1_2715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_868 (ec41470_3400_1_2054 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_868 (ec41470_3400_1_510 p) (ec41470_3400_1_2054 p r) (ec41470_3400_1_2691 p r)

private theorem ec41470_3400_1_2716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_868 (ec41470_3400_1_510 p) (ec41470_3400_1_2054 p r) (ec41470_3400_1_2691 p r)

private theorem ec41470_3400_1_2720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_831 (ec41470_3400_1_2031 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_831 (ec41470_3400_1_557 p) (ec41470_3400_1_2031 p r) (ec41470_3400_1_2705 p r)

private theorem ec41470_3400_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_557 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_852 (ec41470_3400_1_557 p) (ec41470_3400_1_2047 p r) (ec41470_3400_1_2715 p r)

private theorem ec41470_3400_1_2731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_852 (ec41470_3400_1_2047 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_852 (ec41470_3400_1_557 p) (ec41470_3400_1_2047 p r) (ec41470_3400_1_2715 p r)

private theorem ec41470_3400_1_2737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_819 (ec41470_3400_1_2026 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_819 (ec41470_3400_1_112 p) (ec41470_3400_1_2026 p r) (ec41470_3400_1_2720 p r)

private theorem ec41470_3400_1_2742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_188 p) ec41470_3400_1_1201 → @LE.le Real Real.instLE (ec41470_3400_1_557 p) (ec41470_3400_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1364 ec41470_3400_1_1201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2213 p r (ec41470_3400_1_557 p) (ec41470_3400_1_188 p) ec41470_3400_1_1364 ec41470_3400_1_1201 (ec41470_3400_1_2730 p r)

private theorem ec41470_3400_1_2745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_843 (ec41470_3400_1_2041 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_843 (ec41470_3400_1_112 p) (ec41470_3400_1_2041 p r) (ec41470_3400_1_2731 p r)

private theorem ec41470_3400_1_2752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_799 (ec41470_3400_1_2022 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_799 ec41470_3400_1_73 (ec41470_3400_1_2022 p r) (ec41470_3400_1_2737 p r)

private theorem ec41470_3400_1_2753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_799) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_799 ec41470_3400_1_73 (ec41470_3400_1_2022 p r) (ec41470_3400_1_2737 p r)

private theorem ec41470_3400_1_2759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_839 (ec41470_3400_1_2036 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_839 ec41470_3400_1_73 (ec41470_3400_1_2036 p r) (ec41470_3400_1_2745 p r)

private theorem ec41470_3400_1_2760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_839) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_839 ec41470_3400_1_73 (ec41470_3400_1_2036 p r) (ec41470_3400_1_2745 p r)

private theorem ec41470_3400_1_2761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_839) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_839 ec41470_3400_1_73 (ec41470_3400_1_2036 p r) (ec41470_3400_1_2745 p r)

private theorem ec41470_3400_1_2769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r))) (Nat.mul (nat_lit 256) ec41470_3400_1_1287) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1287) ec41470_3400_1_1350)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2393 p r (ec41470_3400_1_2706 p r)

private theorem ec41470_3400_1_2771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_212 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_780) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_780 (ec41470_3400_1_212 p) (ec41470_3400_1_2009 p r) (ec41470_3400_1_2752 p r)

private theorem ec41470_3400_1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_780 (ec41470_3400_1_2009 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_780 (ec41470_3400_1_212 p) (ec41470_3400_1_2009 p r) (ec41470_3400_1_2752 p r)

private theorem ec41470_3400_1_2777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_956 p) (ec41470_3400_1_187 p))) (Nat.add ec41470_3400_1_1442 ec41470_3400_1_1447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2587 p r (ec41470_3400_1_2555 p r)

private theorem ec41470_3400_1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_138 ec41470_3400_1_1275 → @Eq Real ec41470_3400_1_73 ec41470_3400_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1352 ec41470_3400_1_1275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2211 p r ec41470_3400_1_73 ec41470_3400_1_138 ec41470_3400_1_1352 ec41470_3400_1_1275 (ec41470_3400_1_2760 p r)

private theorem ec41470_3400_1_2781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p))) (Nat.mul (nat_lit 256) ec41470_3400_1_1314) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1314) ec41470_3400_1_1369)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2409 p r (ec41470_3400_1_2716 p r)

private theorem ec41470_3400_1_2782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_824 (ec41470_3400_1_2032 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_824 (ec41470_3400_1_212 p) (ec41470_3400_1_2032 p r) (ec41470_3400_1_2759 p r)

private theorem ec41470_3400_1_2783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_212 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_824) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_824 (ec41470_3400_1_212 p) (ec41470_3400_1_2032 p r) (ec41470_3400_1_2759 p r)

private theorem ec41470_3400_1_2788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_73 ec41470_3400_1_1331 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_212 p) ec41470_3400_1_73) (Nat.add ec41470_3400_1_1321 ec41470_3400_1_1331) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2190 p r (ec41470_3400_1_212 p) ec41470_3400_1_73 ec41470_3400_1_1321 ec41470_3400_1_1331 (ec41470_3400_1_2771 p r)

private theorem ec41470_3400_1_2796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_773 (ec41470_3400_1_1995 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_773 (ec41470_3400_1_211 p) (ec41470_3400_1_1995 p r) (ec41470_3400_1_2772 p r)

private theorem ec41470_3400_1_2798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_1035 p) ec41470_3400_1_1433 → @Eq Real (ec41470_3400_1_1035 p) (ec41470_3400_1_1005 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1764 ec41470_3400_1_1433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r (ec41470_3400_1_1005 p) (ec41470_3400_1_1035 p) ec41470_3400_1_1764 ec41470_3400_1_1433 (ec41470_3400_1_2777 p r)

private theorem ec41470_3400_1_2799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_956 p) (ec41470_3400_1_187 p))) (Nat.add ec41470_3400_1_1420 ec41470_3400_1_1425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2598 p r (ec41470_3400_1_2567 p r)

private theorem ec41470_3400_1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_73 ec41470_3400_1_1348 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_212 p) ec41470_3400_1_73) (Nat.add ec41470_3400_1_1343 ec41470_3400_1_1348) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2212 p r (ec41470_3400_1_212 p) ec41470_3400_1_73 ec41470_3400_1_1343 ec41470_3400_1_1348 (ec41470_3400_1_2783 p r)

private theorem ec41470_3400_1_2804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_797 (ec41470_3400_1_2027 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_797 (ec41470_3400_1_211 p) (ec41470_3400_1_2027 p r) (ec41470_3400_1_2782 p r)

private theorem ec41470_3400_1_2812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_186 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_733 (ec41470_3400_1_186 p) (ec41470_3400_1_1986 p r) (ec41470_3400_1_2796 p r)

private theorem ec41470_3400_1_2814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_733 (ec41470_3400_1_1986 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_733 (ec41470_3400_1_186 p) (ec41470_3400_1_1986 p r) (ec41470_3400_1_2796 p r)

private theorem ec41470_3400_1_2816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_1035 p) ec41470_3400_1_1408 → @Eq Real (ec41470_3400_1_1035 p) (ec41470_3400_1_1005 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1750 ec41470_3400_1_1408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_1005 p) (ec41470_3400_1_1035 p) ec41470_3400_1_1750 ec41470_3400_1_1408 (ec41470_3400_1_2799 p r)

private theorem ec41470_3400_1_2819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_186 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_783) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_783 (ec41470_3400_1_186 p) (ec41470_3400_1_2023 p r) (ec41470_3400_1_2804 p r)

private theorem ec41470_3400_1_2820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_783 (ec41470_3400_1_2023 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_783 (ec41470_3400_1_186 p) (ec41470_3400_1_2023 p r) (ec41470_3400_1_2804 p r)

private theorem ec41470_3400_1_2826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_71 p)) ec41470_3400_1_1391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_186 p) (ec41470_3400_1_71 p))) (Nat.add ec41470_3400_1_1307 ec41470_3400_1_1391) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2192 p r (ec41470_3400_1_186 p) (ec41470_3400_1_71 p) ec41470_3400_1_1307 ec41470_3400_1_1391 (ec41470_3400_1_2812 p r)

private theorem ec41470_3400_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_721 (ec41470_3400_1_1979 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_721 (ec41470_3400_1_546 p) (ec41470_3400_1_1979 p r) (ec41470_3400_1_2814 p r)

private theorem ec41470_3400_1_2831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_71 p)) ec41470_3400_1_1421 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_186 p) (ec41470_3400_1_71 p))) (Nat.add ec41470_3400_1_1329 ec41470_3400_1_1421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2215 p r (ec41470_3400_1_186 p) (ec41470_3400_1_71 p) ec41470_3400_1_1329 ec41470_3400_1_1421 (ec41470_3400_1_2819 p r)

private theorem ec41470_3400_1_2837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_764 (ec41470_3400_1_2006 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_764 (ec41470_3400_1_546 p) (ec41470_3400_1_2006 p r) (ec41470_3400_1_2820 p r)

private theorem ec41470_3400_1_2841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_696 (ec41470_3400_1_1970 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_696 (ec41470_3400_1_683 p) (ec41470_3400_1_1970 p r) (ec41470_3400_1_2829 p r)

private theorem ec41470_3400_1_2842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_683 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_696 (ec41470_3400_1_683 p) (ec41470_3400_1_1970 p r) (ec41470_3400_1_2829 p r)

private theorem ec41470_3400_1_2852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_385 p) ec41470_3400_1_1639 → @Eq Real (ec41470_3400_1_683 p) (ec41470_3400_1_385 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1291 ec41470_3400_1_1639) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_683 p) (ec41470_3400_1_385 p) ec41470_3400_1_1291 ec41470_3400_1_1639 (ec41470_3400_1_2842 p r)

private theorem ec41470_3400_1_2853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_829 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_734) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_734 (ec41470_3400_1_829 p) (ec41470_3400_1_1985 p r) (ec41470_3400_1_2837 p r)

private theorem ec41470_3400_1_2855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_734 (ec41470_3400_1_1985 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_734 (ec41470_3400_1_829 p) (ec41470_3400_1_1985 p r) (ec41470_3400_1_2837 p r)

private theorem ec41470_3400_1_2857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_48 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_679 (ec41470_3400_1_48 p r) (ec41470_3400_1_1964 p r) (ec41470_3400_1_2841 p r)

private theorem ec41470_3400_1_2858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_679 (ec41470_3400_1_1964 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_679 (ec41470_3400_1_48 p r) (ec41470_3400_1_1964 p r) (ec41470_3400_1_2841 p r)

private theorem ec41470_3400_1_2865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r))) (Nat.mul (nat_lit 256) ec41470_3400_1_1287) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r (ec41470_3400_1_48 p r) ec41470_3400_1_1287 (nat_lit 256) (ec41470_3400_1_2857 p r)

private theorem ec41470_3400_1_2866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p))) (Nat.mul (nat_lit 256) ec41470_3400_1_1314) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2217 p r (ec41470_3400_1_829 p) ec41470_3400_1_1314 (nat_lit 256) (ec41470_3400_1_2853 p r)

private theorem ec41470_3400_1_2868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_646 (ec41470_3400_1_1941 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_646 (ec41470_3400_1_437 p) (ec41470_3400_1_1941 p r) (ec41470_3400_1_2858 p r)

private theorem ec41470_3400_1_2869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_437 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_646) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_646 (ec41470_3400_1_437 p) (ec41470_3400_1_1941 p r) (ec41470_3400_1_2858 p r)

private theorem ec41470_3400_1_2870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_437 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_646) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_646 (ec41470_3400_1_437 p) (ec41470_3400_1_1941 p r) (ec41470_3400_1_2858 p r)

private theorem ec41470_3400_1_2871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_712 (ec41470_3400_1_1982 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_712 (ec41470_3400_1_48 p r) (ec41470_3400_1_1982 p r) (ec41470_3400_1_2855 p r)

private theorem ec41470_3400_1_2872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_48 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_712) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_712 (ec41470_3400_1_48 p r) (ec41470_3400_1_1982 p r) (ec41470_3400_1_2855 p r)

private theorem ec41470_3400_1_2881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_506 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_618) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_618 (ec41470_3400_1_506 p) (ec41470_3400_1_1932 p r) (ec41470_3400_1_2868 p r)

private theorem ec41470_3400_1_2883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_618 (ec41470_3400_1_1932 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_618 (ec41470_3400_1_506 p) (ec41470_3400_1_1932 p r) (ec41470_3400_1_2868 p r)

private theorem ec41470_3400_1_2884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_511 p) ec41470_3400_1_1288 → @LE.le Real Real.instLE (ec41470_3400_1_48 p r) (ec41470_3400_1_511 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1301 ec41470_3400_1_1288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2213 p r (ec41470_3400_1_48 p r) (ec41470_3400_1_511 p) ec41470_3400_1_1301 ec41470_3400_1_1288 (ec41470_3400_1_2872 p r)

private theorem ec41470_3400_1_2886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_689 (ec41470_3400_1_1972 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_689 (ec41470_3400_1_683 p) (ec41470_3400_1_1972 p r) (ec41470_3400_1_2871 p r)

private theorem ec41470_3400_1_2887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_683 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_689) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_689 (ec41470_3400_1_683 p) (ec41470_3400_1_1972 p r) (ec41470_3400_1_2871 p r)

private theorem ec41470_3400_1_2888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_956 p) (ec41470_3400_1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1410 ec41470_3400_1_1444) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2640 p r (ec41470_3400_1_2575 p r)

private theorem ec41470_3400_1_2894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1410 ec41470_3400_1_1444) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2888 p r (ec41470_3400_1_2089 p)

private theorem ec41470_3400_1_2896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_437 p)) ec41470_3400_1_1277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_506 p) (ec41470_3400_1_437 p))) (Nat.add ec41470_3400_1_1263 ec41470_3400_1_1277) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2192 p r (ec41470_3400_1_506 p) (ec41470_3400_1_437 p) ec41470_3400_1_1263 ec41470_3400_1_1277 (ec41470_3400_1_2881 p r)

private theorem ec41470_3400_1_2898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_578 (ec41470_3400_1_1919 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_578 ec41470_3400_1_58 (ec41470_3400_1_1919 p r) (ec41470_3400_1_2883 p r)

private theorem ec41470_3400_1_2902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_385 p) ec41470_3400_1_1667 → @Eq Real (ec41470_3400_1_683 p) (ec41470_3400_1_385 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1298 ec41470_3400_1_1667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2211 p r (ec41470_3400_1_683 p) (ec41470_3400_1_385 p) ec41470_3400_1_1298 ec41470_3400_1_1667 (ec41470_3400_1_2887 p r)

private theorem ec41470_3400_1_2904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_511 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_664) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_664 (ec41470_3400_1_511 p) (ec41470_3400_1_1963 p r) (ec41470_3400_1_2886 p r)

private theorem ec41470_3400_1_2905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_664 (ec41470_3400_1_1963 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_664 (ec41470_3400_1_511 p) (ec41470_3400_1_1963 p r) (ec41470_3400_1_2886 p r)

private theorem ec41470_3400_1_2912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1752) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1752 Bool.false (nat_lit 44879052799) (ec41470_3400_1_2894 p r)

private theorem ec41470_3400_1_2920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_552 (ec41470_3400_1_1884 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_552 (ec41470_3400_1_580 p) (ec41470_3400_1_1884 p r) (ec41470_3400_1_2898 p r)

private theorem ec41470_3400_1_2923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_200 ec41470_3400_1_1169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_511 p) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1288 ec41470_3400_1_1169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2212 p r (ec41470_3400_1_511 p) ec41470_3400_1_200 ec41470_3400_1_1288 ec41470_3400_1_1169 (ec41470_3400_1_2904 p r)

private theorem ec41470_3400_1_2925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_642 (ec41470_3400_1_1942 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_642 (ec41470_3400_1_437 p) (ec41470_3400_1_1942 p r) (ec41470_3400_1_2905 p r)

private theorem ec41470_3400_1_2926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_437 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_642 (ec41470_3400_1_437 p) (ec41470_3400_1_1942 p r) (ec41470_3400_1_2905 p r)

private theorem ec41470_3400_1_2927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_437 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_642 (ec41470_3400_1_437 p) (ec41470_3400_1_1942 p r) (ec41470_3400_1_2905 p r)

private theorem ec41470_3400_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_529 (ec41470_3400_1_1858 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_529 (ec41470_3400_1_104 p r) (ec41470_3400_1_1858 p r) (ec41470_3400_1_2920 p r)

private theorem ec41470_3400_1_2935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_104 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_529 (ec41470_3400_1_104 p r) (ec41470_3400_1_1858 p r) (ec41470_3400_1_2920 p r)

private theorem ec41470_3400_1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_619 (ec41470_3400_1_1933 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_619 (ec41470_3400_1_506 p) (ec41470_3400_1_1933 p r) (ec41470_3400_1_2925 p r)

private theorem ec41470_3400_1_2939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_506 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_619) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_619 (ec41470_3400_1_506 p) (ec41470_3400_1_1933 p r) (ec41470_3400_1_2925 p r)

private theorem ec41470_3400_1_2949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_499 (ec41470_3400_1_1777 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_499 (ec41470_3400_1_720 p) (ec41470_3400_1_1777 p r) (ec41470_3400_1_2934 p r)

private theorem ec41470_3400_1_2950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_720 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_499) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_499 (ec41470_3400_1_720 p) (ec41470_3400_1_1777 p r) (ec41470_3400_1_2934 p r)

private theorem ec41470_3400_1_2954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_437 p)) ec41470_3400_1_1284 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_506 p) (ec41470_3400_1_437 p))) (Nat.add ec41470_3400_1_1278 ec41470_3400_1_1284) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2215 p r (ec41470_3400_1_506 p) (ec41470_3400_1_437 p) ec41470_3400_1_1278 ec41470_3400_1_1284 (ec41470_3400_1_2939 p r)

private theorem ec41470_3400_1_2956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_597 (ec41470_3400_1_1920 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_597 ec41470_3400_1_58 (ec41470_3400_1_1920 p r) (ec41470_3400_1_2938 p r)

private theorem ec41470_3400_1_2957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_597) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_597 ec41470_3400_1_58 (ec41470_3400_1_1920 p r) (ec41470_3400_1_2938 p r)

private theorem ec41470_3400_1_2962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_757 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_479 (ec41470_3400_1_757 p) (ec41470_3400_1_1658 p r) (ec41470_3400_1_2949 p r)

private theorem ec41470_3400_1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_479 (ec41470_3400_1_1658 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_479 (ec41470_3400_1_757 p) (ec41470_3400_1_1658 p r) (ec41470_3400_1_2949 p r)

private theorem ec41470_3400_1_2964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_757 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_479) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_479 (ec41470_3400_1_757 p) (ec41470_3400_1_1658 p r) (ec41470_3400_1_2949 p r)

private theorem ec41470_3400_1_2969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1_58) (Nat.mul (nat_lit 1) ec41470_3400_1_1271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2224 p r (nat_lit 1) (ec41470_3400_1_2957 p r)

private theorem ec41470_3400_1_2970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_3400_1_58) (Nat.mul (nat_lit 3) ec41470_3400_1_1271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2224 p r (nat_lit 3) (ec41470_3400_1_2957 p r)

private theorem ec41470_3400_1_2972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_558) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_558 (ec41470_3400_1_580 p) (ec41470_3400_1_1883 p r) (ec41470_3400_1_2956 p r)

private theorem ec41470_3400_1_2973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_558 (ec41470_3400_1_1883 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_558 (ec41470_3400_1_580 p) (ec41470_3400_1_1883 p r) (ec41470_3400_1_2956 p r)

private theorem ec41470_3400_1_2977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_1050 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_454) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_454 (ec41470_3400_1_1050 p) (ec41470_3400_1_1484 p r) (ec41470_3400_1_2963 p r)

private theorem ec41470_3400_1_2978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_454 (ec41470_3400_1_1484 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_454 (ec41470_3400_1_1050 p) (ec41470_3400_1_1484 p r) (ec41470_3400_1_2963 p r)

private theorem ec41470_3400_1_2979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_1050 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_454) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_454 (ec41470_3400_1_1050 p) (ec41470_3400_1_1484 p r) (ec41470_3400_1_2963 p r)

private theorem ec41470_3400_1_2980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_720 p)) ec41470_3400_1_1232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_757 p) (ec41470_3400_1_720 p))) (Nat.add ec41470_3400_1_1217 ec41470_3400_1_1232) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2192 p r (ec41470_3400_1_757 p) (ec41470_3400_1_720 p) ec41470_3400_1_1217 ec41470_3400_1_1232 (ec41470_3400_1_2964 p r)

private theorem ec41470_3400_1_2985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_61 ec41470_3400_1_1161 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1_135 ec41470_3400_1_61) (Nat.add ec41470_3400_1_1280 ec41470_3400_1_1161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2212 p r ec41470_3400_1_135 ec41470_3400_1_61 ec41470_3400_1_1280 ec41470_3400_1_1161 (ec41470_3400_1_2969 p r)

private theorem ec41470_3400_1_2986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_517 (ec41470_3400_1_1859 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_517 (ec41470_3400_1_104 p r) (ec41470_3400_1_1859 p r) (ec41470_3400_1_2973 p r)

private theorem ec41470_3400_1_2988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_104 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_517) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_517 (ec41470_3400_1_104 p r) (ec41470_3400_1_1859 p r) (ec41470_3400_1_2973 p r)

private theorem ec41470_3400_1_2990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_425 (ec41470_3400_1_1328 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_425 (ec41470_3400_1_544 p) (ec41470_3400_1_1328 p r) (ec41470_3400_1_2978 p r)

private theorem ec41470_3400_1_2993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_57) ec41470_3400_1_1487 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_1050 p) ec41470_3400_1_57)) (Nat.add ec41470_3400_1_1213 ec41470_3400_1_1487) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2192 p r (ec41470_3400_1_1050 p) ec41470_3400_1_57 ec41470_3400_1_1213 ec41470_3400_1_1487 (ec41470_3400_1_2977 p r)

private theorem ec41470_3400_1_3002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_720 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_507) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_507 (ec41470_3400_1_720 p) (ec41470_3400_1_1773 p r) (ec41470_3400_1_2986 p r)

private theorem ec41470_3400_1_3004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_507 (ec41470_3400_1_1773 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_507 (ec41470_3400_1_720 p) (ec41470_3400_1_1773 p r) (ec41470_3400_1_2986 p r)

private theorem ec41470_3400_1_3005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_390 (ec41470_3400_1_1237 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_390 (ec41470_3400_1_188 p) (ec41470_3400_1_1237 p r) (ec41470_3400_1_2990 p r)

private theorem ec41470_3400_1_3019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_472 (ec41470_3400_1_1657 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_472 (ec41470_3400_1_757 p) (ec41470_3400_1_1657 p r) (ec41470_3400_1_3004 p r)

private theorem ec41470_3400_1_3020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_757 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_472 (ec41470_3400_1_757 p) (ec41470_3400_1_1657 p r) (ec41470_3400_1_3004 p r)

private theorem ec41470_3400_1_3021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_757 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_472 (ec41470_3400_1_757 p) (ec41470_3400_1_1657 p r) (ec41470_3400_1_3004 p r)

private theorem ec41470_3400_1_3024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_300 (ec41470_3400_1_1039 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_300 ec41470_3400_1_503 (ec41470_3400_1_1039 p r) (ec41470_3400_1_3005 p r)

private theorem ec41470_3400_1_3035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_268 (ec41470_3400_1_810 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_268 (ec41470_3400_1_547 p) (ec41470_3400_1_810 p r) (ec41470_3400_1_3024 p r)

private theorem ec41470_3400_1_3038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_1050 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_452) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_452 (ec41470_3400_1_1050 p) (ec41470_3400_1_1483 p r) (ec41470_3400_1_3019 p r)

private theorem ec41470_3400_1_3039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_452 (ec41470_3400_1_1483 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_452 (ec41470_3400_1_1050 p) (ec41470_3400_1_1483 p r) (ec41470_3400_1_3019 p r)

private theorem ec41470_3400_1_3040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_1050 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_452) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_452 (ec41470_3400_1_1050 p) (ec41470_3400_1_1483 p r) (ec41470_3400_1_3019 p r)

private theorem ec41470_3400_1_3046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_720 p)) ec41470_3400_1_1236 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_757 p) (ec41470_3400_1_720 p))) (Nat.add ec41470_3400_1_1230 ec41470_3400_1_1236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2215 p r (ec41470_3400_1_757 p) (ec41470_3400_1_720 p) ec41470_3400_1_1230 ec41470_3400_1_1236 (ec41470_3400_1_3021 p r)

private theorem ec41470_3400_1_3060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_167 (ec41470_3400_1_675 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_167 ec41470_3400_1_61 (ec41470_3400_1_675 p r) (ec41470_3400_1_3035 p r)

private theorem ec41470_3400_1_3067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_544 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_423) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_423 (ec41470_3400_1_544 p) (ec41470_3400_1_1332 p r) (ec41470_3400_1_3039 p r)

private theorem ec41470_3400_1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_423 (ec41470_3400_1_1332 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_423 (ec41470_3400_1_544 p) (ec41470_3400_1_1332 p r) (ec41470_3400_1_3039 p r)

private theorem ec41470_3400_1_3069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_57) ec41470_3400_1_1498 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_1050 p) ec41470_3400_1_57)) (Nat.add ec41470_3400_1_1224 ec41470_3400_1_1498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2215 p r (ec41470_3400_1_1050 p) ec41470_3400_1_57 ec41470_3400_1_1224 ec41470_3400_1_1498 (ec41470_3400_1_3040 p r)

private theorem ec41470_3400_1_3079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_1050 p) ec41470_3400_1_57)) (Nat.add ec41470_3400_1_1213 ec41470_3400_1_1487) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2993 p r (ec41470_3400_1_2368 p r)

private theorem ec41470_3400_1_3084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_108 ec41470_3400_1_489 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_108 (ec41470_3400_1_148 p r) ec41470_3400_1_489 (ec41470_3400_1_3060 p r)

private theorem ec41470_3400_1_3085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_108 (ec41470_3400_1_148 p r) ec41470_3400_1_489 (ec41470_3400_1_3060 p r)

private theorem ec41470_3400_1_3090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_373 (ec41470_3400_1_1240 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_373 (ec41470_3400_1_188 p) (ec41470_3400_1_1240 p r) (ec41470_3400_1_3068 p r)

private theorem ec41470_3400_1_3092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_188 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_373) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_373 (ec41470_3400_1_188 p) (ec41470_3400_1_1240 p r) (ec41470_3400_1_3068 p r)

private theorem ec41470_3400_1_3093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_580 p)) ec41470_3400_1_1258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_544 p) (ec41470_3400_1_580 p))) (Nat.add ec41470_3400_1_1211 ec41470_3400_1_1258) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2215 p r (ec41470_3400_1_544 p) (ec41470_3400_1_580 p) ec41470_3400_1_1211 ec41470_3400_1_1258 (ec41470_3400_1_3067 p r)

private theorem ec41470_3400_1_3107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_24 ec41470_3400_1_140 ec41470_3400_1_267 (ec41470_3400_1_3084 p r)

private theorem ec41470_3400_1_3109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_1226 p) ec41470_3400_1_1466 → @Eq Real (ec41470_3400_1_1226 p) (ec41470_3400_1_1072 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1677 ec41470_3400_1_1466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_1072 p) (ec41470_3400_1_1226 p) ec41470_3400_1_1677 ec41470_3400_1_1466 (ec41470_3400_1_3079 p r)

private theorem ec41470_3400_1_3113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_344) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_344 ec41470_3400_1_503 (ec41470_3400_1_1038 p r) (ec41470_3400_1_3090 p r)

private theorem ec41470_3400_1_3114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_344 (ec41470_3400_1_1038 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_344 ec41470_3400_1_503 (ec41470_3400_1_1038 p r) (ec41470_3400_1_3090 p r)

private theorem ec41470_3400_1_3120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_556 p) (ec41470_3400_1_56 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1372 ec41470_3400_1_1402) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2708 p r (ec41470_3400_1_2642 p r)

private theorem ec41470_3400_1_3121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1372 ec41470_3400_1_1402) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3120 p r (ec41470_3400_1_856 p)

private theorem ec41470_3400_1_3124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_1035 p) (ec41470_3400_1_1005 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1764 ec41470_3400_1_1433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2798 p r (ec41470_3400_1_2595 p r)

private theorem ec41470_3400_1_3128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3400_1_140)) (Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1_1107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r ec41470_3400_1_140 ec41470_3400_1_1107 (nat_lit 18446744073709551616) (ec41470_3400_1_3107 p r)

private theorem ec41470_3400_1_3132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_238 (ec41470_3400_1_808 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_238 (ec41470_3400_1_547 p) (ec41470_3400_1_808 p r) (ec41470_3400_1_3114 p r)

private theorem ec41470_3400_1_3133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_547 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_238 (ec41470_3400_1_547 p) (ec41470_3400_1_808 p r) (ec41470_3400_1_3114 p r)

private theorem ec41470_3400_1_3135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec41470_3400_1_503) (Nat.mul (nat_lit 406) ec41470_3400_1_1182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2220 p r ec41470_3400_1_503 ec41470_3400_1_1182 (nat_lit 406) (ec41470_3400_1_3113 p r)

private theorem ec41470_3400_1_3137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_498 p) ec41470_3400_1_58) (Nat.add ec41470_3400_1_1486 ec41470_3400_1_1271) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2486 p r (ec41470_3400_1_2957 p r)

private theorem ec41470_3400_1_3140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 40391147519999)) ec41470_3400_1_1723) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1723 Bool.false (nat_lit 40391147519999) (ec41470_3400_1_3121 p r)

private theorem ec41470_3400_1_3146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_510 p) ec41470_3400_1_1350 → @LT.lt Real Real.instLT ec41470_3400_1_214 (ec41470_3400_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1125 ec41470_3400_1_1350) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2195 p r ec41470_3400_1_214 (ec41470_3400_1_510 p) ec41470_3400_1_1125 ec41470_3400_1_1350 (ec41470_3400_1_3128 p r)

private theorem ec41470_3400_1_3147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1764 ec41470_3400_1_1433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3124 p r (ec41470_3400_1_2230 p)

private theorem ec41470_3400_1_3148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_168 ec41470_3400_1_61 (ec41470_3400_1_669 p r) (ec41470_3400_1_3132 p r)

private theorem ec41470_3400_1_3149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_168 (ec41470_3400_1_669 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_168 ec41470_3400_1_61 (ec41470_3400_1_669 p r) (ec41470_3400_1_3132 p r)

private theorem ec41470_3400_1_3150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_168 ec41470_3400_1_61 (ec41470_3400_1_669 p r) (ec41470_3400_1_3132 p r)

private theorem ec41470_3400_1_3151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1_547 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1_1179) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2217 p r (ec41470_3400_1_547 p) ec41470_3400_1_1179 (nat_lit 65536) (ec41470_3400_1_3133 p r)

private theorem ec41470_3400_1_3158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_1035 p) (ec41470_3400_1_1005 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1750 ec41470_3400_1_1408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2816 p r (ec41470_3400_1_2600 p r)

private theorem ec41470_3400_1_3163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1863 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1729 ec41470_3400_1_1863) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1729 ec41470_3400_1_1863 Bool.false Bool.true (ec41470_3400_1_3140 p r)

private theorem ec41470_3400_1_3164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_445 p r) (ec41470_3400_1_148 p r)) (Nat.add ec41470_3400_1_1495 ec41470_3400_1_1129) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2353 p r (ec41470_3400_1_3085 p r)

private theorem ec41470_3400_1_3170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_1050 p) ec41470_3400_1_57)) (Nat.add ec41470_3400_1_1224 ec41470_3400_1_1498) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3069 p r (ec41470_3400_1_2385 p r)

private theorem ec41470_3400_1_3171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1925) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1925 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3147 p r)

private theorem ec41470_3400_1_3172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 ec41470_3400_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r ec41470_3400_1_90 ec41470_3400_1_140 (ec41470_3400_1_492 p r) (ec41470_3400_1_3149 p r)

private theorem ec41470_3400_1_3173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_90 ec41470_3400_1_140 (ec41470_3400_1_492 p r) (ec41470_3400_1_3149 p r)

private theorem ec41470_3400_1_3174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_90 (ec41470_3400_1_492 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_90 ec41470_3400_1_140 (ec41470_3400_1_492 p r) (ec41470_3400_1_3149 p r)

private theorem ec41470_3400_1_3175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1_61)) (Nat.mul (nat_lit 256) ec41470_3400_1_1166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2217 p r ec41470_3400_1_61 ec41470_3400_1_1166 (nat_lit 256) (ec41470_3400_1_3148 p r)

private theorem ec41470_3400_1_3178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_639 p) ec41470_3400_1_1607 → @LT.lt Real Real.instLT (ec41470_3400_1_568 p) (ec41470_3400_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1190 ec41470_3400_1_1607) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2216 p r (ec41470_3400_1_568 p) (ec41470_3400_1_639 p) ec41470_3400_1_1190 ec41470_3400_1_1607 (ec41470_3400_1_3151 p r)

private theorem ec41470_3400_1_3185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1750 ec41470_3400_1_1408) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3158 p r (ec41470_3400_1_2230 p)

private theorem ec41470_3400_1_3192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r) ec41470_3400_1_38 ec41470_3400_1_251 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2209 p r ec41470_3400_1_38 (ec41470_3400_1_148 p r) ec41470_3400_1_251 (ec41470_3400_1_3174 p r)

private theorem ec41470_3400_1_3193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (ec41470_3400_1_148 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 ec41470_3400_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r ec41470_3400_1_38 (ec41470_3400_1_148 p r) ec41470_3400_1_251 (ec41470_3400_1_3174 p r)

private theorem ec41470_3400_1_3194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1_140) (Nat.mul (nat_lit 1048576) ec41470_3400_1_1154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2223 p r (nat_lit 1048576) (ec41470_3400_1_3173 p r)

private theorem ec41470_3400_1_3195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3400_1_140)) (Nat.mul (nat_lit 18446744073709551616) ec41470_3400_1_1151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2217 p r ec41470_3400_1_140 ec41470_3400_1_1151 (nat_lit 18446744073709551616) (ec41470_3400_1_3172 p r)

private theorem ec41470_3400_1_3197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_1226 p) ec41470_3400_1_1477 → @Eq Real (ec41470_3400_1_1226 p) (ec41470_3400_1_1072 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1691 ec41470_3400_1_1477) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r (ec41470_3400_1_1072 p) (ec41470_3400_1_1226 p) ec41470_3400_1_1691 ec41470_3400_1_1477 (ec41470_3400_1_3170 p r)

private theorem ec41470_3400_1_3198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_528 ec41470_3400_1_1195 → @LE.le Real Real.instLE ec41470_3400_1_134 ec41470_3400_1_528 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1177 ec41470_3400_1_1195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2213 p r ec41470_3400_1_134 ec41470_3400_1_528 ec41470_3400_1_1177 ec41470_3400_1_1195 (ec41470_3400_1_3175 p r)

private theorem ec41470_3400_1_3206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1918 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3185 p r)

private theorem ec41470_3400_1_3211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1095 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2208 p r (nat_lit 1) ec41470_3400_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1953196044831649394388800184242807518080000)) (ec41470_3400_1_3192 p r)

private theorem ec41470_3400_1_3212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1095 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2206 p r (nat_lit 1) ec41470_3400_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1953196044831649394388800184242807518080000)) (ec41470_3400_1_3192 p r)

private theorem ec41470_3400_1_3216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_510 p) ec41470_3400_1_1369 → @LT.lt Real Real.instLT ec41470_3400_1_214 (ec41470_3400_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1171 ec41470_3400_1_1369) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2216 p r ec41470_3400_1_214 (ec41470_3400_1_510 p) ec41470_3400_1_1171 ec41470_3400_1_1369 (ec41470_3400_1_3195 p r)

private theorem ec41470_3400_1_3221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_186 p) (ec41470_3400_1_71 p))) (Nat.add ec41470_3400_1_1307 ec41470_3400_1_1391) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2826 p r (ec41470_3400_1_2624 p r)

private theorem ec41470_3400_1_3223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_60)) ec41470_3400_1_1106 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2219 p r ec41470_3400_1_60 ec41470_3400_1_1106 (ec41470_3400_1_3212 p r)

private theorem ec41470_3400_1_3225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_338 ec41470_3400_1_1556 → @Eq Real ec41470_3400_1_60 ec41470_3400_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1105 ec41470_3400_1_1556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2211 p r ec41470_3400_1_60 ec41470_3400_1_338 ec41470_3400_1_1105 ec41470_3400_1_1556 (ec41470_3400_1_3211 p r)

private theorem ec41470_3400_1_3228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_186 p) (ec41470_3400_1_71 p))) (Nat.add ec41470_3400_1_1329 ec41470_3400_1_1421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2831 p r (ec41470_3400_1_2620 p r)

private theorem ec41470_3400_1_3233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_437 p) ec41470_3400_1_1273 → @Eq Real (ec41470_3400_1_437 p) (ec41470_3400_1_356 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1671 ec41470_3400_1_1273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_356 p) (ec41470_3400_1_437 p) ec41470_3400_1_1671 ec41470_3400_1_1273 (ec41470_3400_1_3221 p r)

private theorem ec41470_3400_1_3235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) ec41470_3400_1_57 ec41470_3400_1_1499 → @Eq Real ec41470_3400_1_57 ec41470_3400_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1106 ec41470_3400_1_1499) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r ec41470_3400_1_99 ec41470_3400_1_57 ec41470_3400_1_1106 ec41470_3400_1_1499 (ec41470_3400_1_3223 p r)

private theorem ec41470_3400_1_3241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_437 p) ec41470_3400_1_1283 → @Eq Real (ec41470_3400_1_437 p) (ec41470_3400_1_356 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1698 ec41470_3400_1_1283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r (ec41470_3400_1_356 p) (ec41470_3400_1_437 p) ec41470_3400_1_1698 ec41470_3400_1_1283 (ec41470_3400_1_3228 p r)

private theorem ec41470_3400_1_3245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_445 p r) (ec41470_3400_1_148 p r)) (Nat.add ec41470_3400_1_1501 ec41470_3400_1_1133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2356 p r (ec41470_3400_1_3193 p r)

private theorem ec41470_3400_1_3252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_187 p) (ec41470_3400_1_104 p r)) (Nat.add ec41470_3400_1_1428 ec41470_3400_1_1238) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2577 p r (ec41470_3400_1_2935 p r)

private theorem ec41470_3400_1_3258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_1226 p) (ec41470_3400_1_1072 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1677 ec41470_3400_1_1466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3109 p r (ec41470_3400_1_2493 p r)

private theorem ec41470_3400_1_3261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_602 p r) (ec41470_3400_1_541 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1479 ec41470_3400_1_1655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2455 p r (ec41470_3400_1_3164 p r)

private theorem ec41470_3400_1_3263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1479 ec41470_3400_1_1655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3261 p r (ec41470_3400_1_1743 p r)

private theorem ec41470_3400_1_3266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1898) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1898 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3263 p r)

private theorem ec41470_3400_1_3268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_57 ec41470_3400_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1106 ec41470_3400_1_1499) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3235 p r (ec41470_3400_1_2383 p r)

private theorem ec41470_3400_1_3269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1106 ec41470_3400_1_1499) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3268 p r ec41470_3400_1_39

private theorem ec41470_3400_1_3270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_187 p) (ec41470_3400_1_104 p r)) (Nat.add ec41470_3400_1_1449 ec41470_3400_1_1250) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2570 p r (ec41470_3400_1_2988 p r)

private theorem ec41470_3400_1_3271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1677 ec41470_3400_1_1466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3258 p r (ec41470_3400_1_2272 p)

private theorem ec41470_3400_1_3273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1872 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1899 ec41470_3400_1_1872) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1899 ec41470_3400_1_1872 Bool.false Bool.false (ec41470_3400_1_3266 p r)

private theorem ec41470_3400_1_3279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_445 p r) (ec41470_3400_1_374 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1494 ec41470_3400_1_1653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2354 p r (ec41470_3400_1_3252 p r)

private theorem ec41470_3400_1_3280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1494 ec41470_3400_1_1653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3279 p r (ec41470_3400_1_1663 p r)

private theorem ec41470_3400_1_3281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1654) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1654 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3269 p r)

private theorem ec41470_3400_1_3282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1901) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1901 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3271 p r)

private theorem ec41470_3400_1_3287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1900 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3280 p r)

private theorem ec41470_3400_1_3288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1662 ec41470_3400_1_1936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1662 ec41470_3400_1_1936 Bool.false Bool.false (ec41470_3400_1_3281 p r)

private theorem ec41470_3400_1_3289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_814 p) (ec41470_3400_1_575 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1471 ec41470_3400_1_1701) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2523 p r (ec41470_3400_1_3137 p r)

private theorem ec41470_3400_1_3290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_1226 p) (ec41470_3400_1_1072 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1691 ec41470_3400_1_1477) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3197 p r (ec41470_3400_1_2500 p r)

private theorem ec41470_3400_1_3291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1471 ec41470_3400_1_1701) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3289 p r (ec41470_3400_1_1500 p)

private theorem ec41470_3400_1_3294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2004 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1902 ec41470_3400_1_2004) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1902 ec41470_3400_1_2004 Bool.false Bool.false (ec41470_3400_1_3287 p r)

private theorem ec41470_3400_1_3295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_212 p) ec41470_3400_1_73) (Nat.add ec41470_3400_1_1321 ec41470_3400_1_1331) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2788 p r (ec41470_3400_1_2753 p r)

private theorem ec41470_3400_1_3296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1915) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1915 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3291 p r)

private theorem ec41470_3400_1_3297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_602 p r) (ec41470_3400_1_541 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1493 ec41470_3400_1_1665) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2456 p r (ec41470_3400_1_3245 p r)

private theorem ec41470_3400_1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1493 ec41470_3400_1_1665) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3297 p r (ec41470_3400_1_1743 p r)

private theorem ec41470_3400_1_3300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_445 p r) (ec41470_3400_1_374 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1502 ec41470_3400_1_1673) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2357 p r (ec41470_3400_1_3270 p r)

private theorem ec41470_3400_1_3301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1502 ec41470_3400_1_1673) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3300 p r (ec41470_3400_1_1663 p r)

private theorem ec41470_3400_1_3306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_212 p) ec41470_3400_1_73) (Nat.add ec41470_3400_1_1343 ec41470_3400_1_1348) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2800 p r (ec41470_3400_1_2761 p r)

private theorem ec41470_3400_1_3307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1691 ec41470_3400_1_1477) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3290 p r (ec41470_3400_1_2272 p)

private theorem ec41470_3400_1_3308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1903) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1903 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3299 p r)

private theorem ec41470_3400_1_3309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1911) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1911 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3301 p r)

private theorem ec41470_3400_1_3318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1912) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1912 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3307 p r)

private theorem ec41470_3400_1_3322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1882 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1908 ec41470_3400_1_1882) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1908 ec41470_3400_1_1882 Bool.false Bool.false (ec41470_3400_1_3308 p r)

private theorem ec41470_3400_1_3326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1914 ec41470_3400_1_2012) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1914 ec41470_3400_1_2012 Bool.false Bool.false (ec41470_3400_1_3309 p r)

private theorem ec41470_3400_1_3338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1287) ec41470_3400_1_1350)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2769 p r (ec41470_3400_1_2865 p r)

private theorem ec41470_3400_1_3339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (Nat.add ec41470_3400_1_2355 (Nat.mul (Nat.succ (nat_lit 87654424)) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1287) ec41470_3400_1_1350)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3338 p r (nat_lit 87654424)

private theorem ec41470_3400_1_3340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3339 p r ((by decide +kernel))

private theorem ec41470_3400_1_3341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_2355 Bool.true → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3340 p r Bool.true

private theorem ec41470_3400_1_3344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1314) ec41470_3400_1_1369)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2781 p r (ec41470_3400_1_2866 p r)

private theorem ec41470_3400_1_3345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (Nat.add ec41470_3400_1_2359 (Nat.mul (Nat.succ (nat_lit 87654424)) (Nat.add (Nat.mul (nat_lit 256) ec41470_3400_1_1314) ec41470_3400_1_1369)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3344 p r (nat_lit 87654424)

private theorem ec41470_3400_1_3346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 s → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3345 p r ((by decide +kernel))

private theorem ec41470_3400_1_3347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1953196044831649394388800184242807518080000) ec41470_3400_1_1095 (ec41470_3400_1_2203 p r)) ec41470_3400_1_2359 Bool.true → @LE.le Real Real.instLE (ec41470_3400_1_510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_3400_1_829 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3346 p r Bool.true

private theorem ec41470_3400_1_3372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_73 ec41470_3400_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1352 ec41470_3400_1_1275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2780 p r (ec41470_3400_1_2970 p r)

private theorem ec41470_3400_1_3373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1352 ec41470_3400_1_1275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3372 p r ec41470_3400_1_225

private theorem ec41470_3400_1_3378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1631) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1631 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3373 p r)

private theorem ec41470_3400_1_3384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_506 p) (ec41470_3400_1_437 p))) (Nat.add ec41470_3400_1_1263 ec41470_3400_1_1277) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2896 p r (ec41470_3400_1_2869 p r)

private theorem ec41470_3400_1_3385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1755 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1634 ec41470_3400_1_1755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1634 ec41470_3400_1_1755 Bool.false Bool.false (ec41470_3400_1_3378 p r)

private theorem ec41470_3400_1_3387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_757 p) ec41470_3400_1_1221 → @Eq Real (ec41470_3400_1_757 p) (ec41470_3400_1_722 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1587 ec41470_3400_1_1221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_722 p) (ec41470_3400_1_757 p) ec41470_3400_1_1587 ec41470_3400_1_1221 (ec41470_3400_1_3384 p r)

private theorem ec41470_3400_1_3391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_48 p r) (ec41470_3400_1_511 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1301 ec41470_3400_1_1288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2884 p r (ec41470_3400_1_2904 p r)

private theorem ec41470_3400_1_3393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1_214 (ec41470_3400_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1125 ec41470_3400_1_1350) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3146 p r (ec41470_3400_1_2706 p r)

private theorem ec41470_3400_1_3394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_557 p) (ec41470_3400_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1364 ec41470_3400_1_1201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2742 p r (ec41470_3400_1_3092 p r)

private theorem ec41470_3400_1_3395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1364 ec41470_3400_1_1201) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3394 p r (ec41470_3400_1_889 p)

private theorem ec41470_3400_1_3399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_508 p) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1386 ec41470_3400_1_1169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2684 p r (ec41470_3400_1_3194 p r)

private theorem ec41470_3400_1_3400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 26470742438707199999999)) ec41470_3400_1_1604) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1604 Bool.false (nat_lit 26470742438707199999999) (ec41470_3400_1_3395 p r)

private theorem ec41470_3400_1_3404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1975 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1611 ec41470_3400_1_1975) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1611 ec41470_3400_1_1975 Bool.false Bool.true (ec41470_3400_1_3400 p r)

private theorem ec41470_3400_1_3411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1_214 (ec41470_3400_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1171 ec41470_3400_1_1369) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3216 p r (ec41470_3400_1_2716 p r)

private theorem ec41470_3400_1_3419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_506 p) (ec41470_3400_1_437 p))) (Nat.add ec41470_3400_1_1278 ec41470_3400_1_1284) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2954 p r (ec41470_3400_1_2927 p r)

private theorem ec41470_3400_1_3424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_757 p) ec41470_3400_1_1228 → @Eq Real (ec41470_3400_1_757 p) (ec41470_3400_1_722 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1596 ec41470_3400_1_1228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r (ec41470_3400_1_722 p) (ec41470_3400_1_757 p) ec41470_3400_1_1596 ec41470_3400_1_1228 (ec41470_3400_1_3419 p r)

private theorem ec41470_3400_1_3431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_757 p) (ec41470_3400_1_720 p))) (Nat.add ec41470_3400_1_1217 ec41470_3400_1_1232) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2980 p r (ec41470_3400_1_2950 p r)

private theorem ec41470_3400_1_3434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1125 ec41470_3400_1_1350) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3393 p r (ec41470_3400_1_2481 p)

private theorem ec41470_3400_1_3439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_1050 p) ec41470_3400_1_1209 → @Eq Real (ec41470_3400_1_1050 p) (ec41470_3400_1_1030 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1558 ec41470_3400_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_1030 p) (ec41470_3400_1_1050 p) ec41470_3400_1_1558 ec41470_3400_1_1209 (ec41470_3400_1_3431 p r)

private theorem ec41470_3400_1_3441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 13235371219353512345574)) ec41470_3400_1_1580) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1580 Bool.true (nat_lit 13235371219353512345574) (ec41470_3400_1_3434 p r)

private theorem ec41470_3400_1_3448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1763 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1582 ec41470_3400_1_1763) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1582 ec41470_3400_1_1763 Bool.true Bool.true (ec41470_3400_1_3441 p r)

private theorem ec41470_3400_1_3452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1171 ec41470_3400_1_1369) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3411 p r (ec41470_3400_1_2481 p)

private theorem ec41470_3400_1_3455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 26470742438707112345574)) ec41470_3400_1_1600) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1600 Bool.true (nat_lit 26470742438707112345574) (ec41470_3400_1_3452 p r)

private theorem ec41470_3400_1_3458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1621 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1603 ec41470_3400_1_1621) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1603 ec41470_3400_1_1621 Bool.true Bool.false (ec41470_3400_1_3455 p r)

private theorem ec41470_3400_1_3462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_544 p) (ec41470_3400_1_580 p))) (Nat.add ec41470_3400_1_1211 ec41470_3400_1_1258) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3093 p r (ec41470_3400_1_2972 p r)

private theorem ec41470_3400_1_3463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_757 p) (ec41470_3400_1_720 p))) (Nat.add ec41470_3400_1_1230 ec41470_3400_1_1236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3046 p r (ec41470_3400_1_3002 p r)

private theorem ec41470_3400_1_3470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_437 p) (ec41470_3400_1_356 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1671 ec41470_3400_1_1273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3233 p r (ec41470_3400_1_2870 p r)

private theorem ec41470_3400_1_3471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_883 p) ec41470_3400_1_1412 → @Eq Real (ec41470_3400_1_883 p) (ec41470_3400_1_849 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1565 ec41470_3400_1_1412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r (ec41470_3400_1_849 p) (ec41470_3400_1_883 p) ec41470_3400_1_1565 ec41470_3400_1_1412 (ec41470_3400_1_3462 p r)

private theorem ec41470_3400_1_3472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (ec41470_3400_1_1050 p) ec41470_3400_1_1225 → @Eq Real (ec41470_3400_1_1050 p) (ec41470_3400_1_1030 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1564 ec41470_3400_1_1225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2218 p r (ec41470_3400_1_1030 p) (ec41470_3400_1_1050 p) ec41470_3400_1_1564 ec41470_3400_1_1225 (ec41470_3400_1_3463 p r)

private theorem ec41470_3400_1_3473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1_511 p) ec41470_3400_1_200) (Nat.add ec41470_3400_1_1288 ec41470_3400_1_1169) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2923 p r (ec41470_3400_1_3194 p r)

private theorem ec41470_3400_1_3476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1671 ec41470_3400_1_1273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3470 p r (ec41470_3400_1_2235 p)

private theorem ec41470_3400_1_3482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1869) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1869 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3476 p r)

private theorem ec41470_3400_1_3485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2207 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1_135 ec41470_3400_1_61) (Nat.add ec41470_3400_1_1280 ec41470_3400_1_1161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2985 p r (ec41470_3400_1_3150 p r)

private theorem ec41470_3400_1_3491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_437 p) (ec41470_3400_1_356 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1698 ec41470_3400_1_1283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3241 p r (ec41470_3400_1_2926 p r)

private theorem ec41470_3400_1_3495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1698 ec41470_3400_1_1283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3491 p r (ec41470_3400_1_2235 p)

private theorem ec41470_3400_1_3498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1878) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1878 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3495 p r)

private theorem ec41470_3400_1_3502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_683 p) (ec41470_3400_1_385 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1291 ec41470_3400_1_1639) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2852 p r (ec41470_3400_1_3295 p r)

private theorem ec41470_3400_1_3503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1291 ec41470_3400_1_1639) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3502 p r (ec41470_3400_1_1766 p)

private theorem ec41470_3400_1_3506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1856) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1856 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3503 p r)

private theorem ec41470_3400_1_3509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1921 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1861 ec41470_3400_1_1921) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1861 ec41470_3400_1_1921 Bool.false Bool.false (ec41470_3400_1_3506 p r)

private theorem ec41470_3400_1_3515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_683 p) (ec41470_3400_1_385 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1298 ec41470_3400_1_1667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2902 p r (ec41470_3400_1_3306 p r)

private theorem ec41470_3400_1_3518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1298 ec41470_3400_1_1667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3515 p r (ec41470_3400_1_1766 p)

private theorem ec41470_3400_1_3520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3400_1_134 ec41470_3400_1_528 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1177 ec41470_3400_1_1195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3198 p r (ec41470_3400_1_3135 p r)

private theorem ec41470_3400_1_3521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1177 ec41470_3400_1_1195) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3520 p r ec41470_3400_1_359

private theorem ec41470_3400_1_3527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1873) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1873 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3518 p r)

private theorem ec41470_3400_1_3530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 175308799)) ec41470_3400_1_1527) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1527 Bool.false (nat_lit 175308799) (ec41470_3400_1_3521 p r)

private theorem ec41470_3400_1_3534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1927 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1874 ec41470_3400_1_1927) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1874 ec41470_3400_1_1927 Bool.false Bool.false (ec41470_3400_1_3527 p r)

private theorem ec41470_3400_1_3544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1_574 p) (ec41470_3400_1_644 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1465 ec41470_3400_1_1567) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2564 p r (ec41470_3400_1_3473 p r)

private theorem ec41470_3400_1_3545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1465 ec41470_3400_1_1567) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3544 p r (ec41470_3400_1_726 p)

private theorem ec41470_3400_1_3549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 12799)) ec41470_3400_1_1860) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1860 Bool.true (nat_lit 12799) (ec41470_3400_1_3545 p r)

private theorem ec41470_3400_1_3559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_883 p) (ec41470_3400_1_849 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1565 ec41470_3400_1_1412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3471 p r (ec41470_3400_1_2632 p r)

private theorem ec41470_3400_1_3561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1565 ec41470_3400_1_1412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3559 p r (ec41470_3400_1_2102 p)

private theorem ec41470_3400_1_3563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1843) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1843 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3561 p r)

private theorem ec41470_3400_1_3565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1634 ec41470_3400_1_1755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3385 p r (ec41470_3400_1_2912 p r)

private theorem ec41470_3400_1_3566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1853 ec41470_3400_1_1917) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1853 ec41470_3400_1_1917 Bool.false Bool.false (ec41470_3400_1_3563 p r)

private theorem ec41470_3400_1_3568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1994 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1953 ec41470_3400_1_1994) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1953 ec41470_3400_1_1994 Bool.false Bool.false (ec41470_3400_1_3565 p r)

private theorem ec41470_3400_1_3576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_757 p) (ec41470_3400_1_722 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1587 ec41470_3400_1_1221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3387 p r (ec41470_3400_1_2962 p r)

private theorem ec41470_3400_1_3577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1587 ec41470_3400_1_1221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3576 p r (ec41470_3400_1_2259 p)

private theorem ec41470_3400_1_3578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1798) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1798 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3577 p r)

private theorem ec41470_3400_1_3580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1989 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1805 ec41470_3400_1_1989) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1805 ec41470_3400_1_1989 Bool.false Bool.false (ec41470_3400_1_3578 p r)

private theorem ec41470_3400_1_3586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_757 p) (ec41470_3400_1_722 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1596 ec41470_3400_1_1228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3424 p r (ec41470_3400_1_3020 p r)

private theorem ec41470_3400_1_3587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_1050 p) (ec41470_3400_1_1030 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1558 ec41470_3400_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3439 p r (ec41470_3400_1_2979 p r)

private theorem ec41470_3400_1_3588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1596 ec41470_3400_1_1228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3586 p r (ec41470_3400_1_2259 p)

private theorem ec41470_3400_1_3589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3400_1_568 p) (ec41470_3400_1_639 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1190 ec41470_3400_1_1607) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3178 p r (ec41470_3400_1_3399 p r)

private theorem ec41470_3400_1_3590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1190 ec41470_3400_1_1607) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3589 p r (ec41470_3400_1_727 p)

private theorem ec41470_3400_1_3591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1810) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1810 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3588 p r)

private theorem ec41470_3400_1_3592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1558 ec41470_3400_1_1209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3587 p r (ec41470_3400_1_2269 p)

private theorem ec41470_3400_1_3593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 40391147519999)) ec41470_3400_1_1807) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1807 Bool.true (nat_lit 40391147519999) (ec41470_3400_1_3590 p r)

private theorem ec41470_3400_1_3596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1762 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3592 p r)

private theorem ec41470_3400_1_3597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1993 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1812 ec41470_3400_1_1993) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1812 ec41470_3400_1_1993 Bool.false Bool.false (ec41470_3400_1_3591 p r)

private theorem ec41470_3400_1_3598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1811 ec41470_3400_1_2003) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1811 ec41470_3400_1_2003 Bool.true Bool.false (ec41470_3400_1_3593 p r)

private theorem ec41470_3400_1_3601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1905 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1767 ec41470_3400_1_1905) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1767 ec41470_3400_1_1905 Bool.false Bool.false (ec41470_3400_1_3596 p r)

private theorem ec41470_3400_1_3606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_1050 p) (ec41470_3400_1_1030 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1564 ec41470_3400_1_1225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3472 p r (ec41470_3400_1_3038 p r)

private theorem ec41470_3400_1_3609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1564 ec41470_3400_1_1225) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3606 p r (ec41470_3400_1_2269 p)

private theorem ec41470_3400_1_3610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1772) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1772 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3609 p r)

private theorem ec41470_3400_1_3611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1778 ec41470_3400_1_1913) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1778 ec41470_3400_1_1913 Bool.false Bool.false (ec41470_3400_1_3610 p r)

private theorem ec41470_3400_1_3614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_60 ec41470_3400_1_338 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1105 ec41470_3400_1_1556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3225 p r (ec41470_3400_1_3485 p r)

private theorem ec41470_3400_1_3615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1105 ec41470_3400_1_1556) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3614 p r ec41470_3400_1_352

private theorem ec41470_3400_1_3617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1_1745) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r ec41470_3400_1_1745 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3615 p r)

private theorem ec41470_3400_1_3618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_1533 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1749 ec41470_3400_1_1533) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_1749 ec41470_3400_1_1533 Bool.false Bool.false (ec41470_3400_1_3617 p r)

private theorem ec41470_3400_1_3620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1861 ec41470_3400_1_1921) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3509 p r (ec41470_3400_1_3206 p r)

private theorem ec41470_3400_1_3621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1899 ec41470_3400_1_1872) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3273 p r (ec41470_3400_1_3482 p r)

private theorem ec41470_3400_1_3622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2057 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2011 ec41470_3400_1_2057) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2011 ec41470_3400_1_2057 Bool.false Bool.false (ec41470_3400_1_3620 p r)

private theorem ec41470_3400_1_3624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1874 ec41470_3400_1_1927) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3534 p r (ec41470_3400_1_3171 p r)

private theorem ec41470_3400_1_3626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2062 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2016 ec41470_3400_1_2062) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_2016 ec41470_3400_1_2062 Bool.false Bool.false (ec41470_3400_1_3624 p r)

private theorem ec41470_3400_1_3627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1729 ec41470_3400_1_1863) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3163 p r (ec41470_3400_1_3549 p r)

private theorem ec41470_3400_1_3629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1908 ec41470_3400_1_1882) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3322 p r (ec41470_3400_1_3498 p r)

private theorem ec41470_3400_1_3641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1853 ec41470_3400_1_1917) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3566 p r (ec41470_3400_1_3296 p r)

private theorem ec41470_3400_1_3646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1767 ec41470_3400_1_1905) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3601 p r (ec41470_3400_1_3282 p r)

private theorem ec41470_3400_1_3650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1778 ec41470_3400_1_1913) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3611 p r (ec41470_3400_1_3318 p r)

private theorem ec41470_3400_1_3653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1902 ec41470_3400_1_2004) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3294 p r (ec41470_3400_1_3621 p r)

private theorem ec41470_3400_1_3656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1914 ec41470_3400_1_2012) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3326 p r (ec41470_3400_1_3629 p r)

private theorem ec41470_3400_1_3659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1611 ec41470_3400_1_1975) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3404 p r (ec41470_3400_1_3627 p r)

private theorem ec41470_3400_1_3660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2048 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2024 ec41470_3400_1_2048) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_2024 ec41470_3400_1_2048 Bool.true Bool.true (ec41470_3400_1_3659 p r)

private theorem ec41470_3400_1_3665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1749 ec41470_3400_1_1533) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3618 p r (ec41470_3400_1_3530 p r)

private theorem ec41470_3400_1_3680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1811 ec41470_3400_1_2003) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3598 p r (ec41470_3400_1_3641 p r)

private theorem ec41470_3400_1_3681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1662 ec41470_3400_1_1936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3288 p r (ec41470_3400_1_3665 p r)

private theorem ec41470_3400_1_3682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1805 ec41470_3400_1_1989) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3580 p r (ec41470_3400_1_3646 p r)

private theorem ec41470_3400_1_3683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2020 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2042 ec41470_3400_1_2020) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2042 ec41470_3400_1_2020 Bool.false Bool.true (ec41470_3400_1_3682 p r)

private theorem ec41470_3400_1_3694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1812 ec41470_3400_1_1993) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3597 p r (ec41470_3400_1_3650 p r)

private theorem ec41470_3400_1_3695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2007 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2044 ec41470_3400_1_2007) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_2044 ec41470_3400_1_2007 Bool.false Bool.true (ec41470_3400_1_3694 p r)

private theorem ec41470_3400_1_3696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2011 ec41470_3400_1_2057) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3622 p r (ec41470_3400_1_3653 p r)

private theorem ec41470_3400_1_3697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2122 ec41470_3400_1_2114) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2122 ec41470_3400_1_2114 Bool.false Bool.true (ec41470_3400_1_3696 p r)

private theorem ec41470_3400_1_3699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2016 ec41470_3400_1_2062) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3626 p r (ec41470_3400_1_3656 p r)

private theorem ec41470_3400_1_3700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2112 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2126 ec41470_3400_1_2112) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_2126 ec41470_3400_1_2112 Bool.false Bool.true (ec41470_3400_1_3699 p r)

private theorem ec41470_3400_1_3708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_1953 ec41470_3400_1_1994) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3568 p r (ec41470_3400_1_3681 p r)

private theorem ec41470_3400_1_3709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2120 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2068 ec41470_3400_1_2120) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2221 p r ec41470_3400_1_2068 ec41470_3400_1_2120 Bool.false Bool.true (ec41470_3400_1_3708 p r)

private theorem ec41470_3400_1_3712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2024 ec41470_3400_1_2048) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3660 p r (ec41470_3400_1_3680 p r)

private theorem ec41470_3400_1_3726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2068 ec41470_3400_1_2120) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3709 p r (ec41470_3400_1_3712 p r)

private theorem ec41470_3400_1_3727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) ec41470_3400_1_2244 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.add ec41470_3400_1_2226 ec41470_3400_1_2244) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2321 p r (ec41470_3400_1_3726 p r)

private theorem ec41470_3400_1_3739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2214 p r

private theorem ec41470_3400_1_3741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r

private theorem ec41470_3400_1_3742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_3740 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p))) ↦ ec41470_3400_1_1222 p (ec41470_3400_1_3740 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_3400_1_3740 p r) (ec41470_3400_1_1205 p) h) (ec41470_3400_1_2352 p)

private theorem ec41470_3400_1_3743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2207 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3739 p r

private theorem ec41470_3400_1_3745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3741 p r

private theorem ec41470_3400_1_3746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_q842 (ec41470_3400_1_3738 p r) (ec41470_3400_1_511 p) (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3400_1_3738 p r) (ec41470_3400_1_511 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 90874012) ec41470_3400_1_515 (ec41470_3400_1_1756 p) (Nat.add ec41470_3400_1_1855 ec41470_3400_1_1949) (ec41470_3400_1_2563 p (ec41470_3400_1_2440 p (ec41470_3400_1_1799 p ec41470_3400_1_1055 ec41470_3400_1_1507 Bool.false Bool.false (ec41470_3400_1_1796 p ec41470_3400_1_1042 Bool.false (nat_lit 275199) (ec41470_3400_1_1793 p ec41470_3400_1_725 (ec41470_3400_1_180 p) ec41470_3400_1_771 ec41470_3400_1_735 (ec41470_3400_1_1792 p ec41470_3400_1_451 ec41470_3400_1_725 (ec41470_3400_1_1547 p) (ec41470_3400_1_2091 p)) (ec41470_3400_1_2149 p) (ec41470_3400_1_2084 p))) (ec41470_3400_1_2415 p (ec41470_3400_1_1796 p ec41470_3400_1_1131 Bool.false (nat_lit 3199) (ec41470_3400_1_2377 p (ec41470_3400_1_605 p (ec41470_3400_1_829 p) (ec41470_3400_1_2087 p) (ec41470_3400_1_3347 p r (ec41470_3400_1_3733_q842 p r (ec41470_3400_1_3727 p r (ec41470_3400_1_3700 p r (ec41470_3400_1_3695 p r (ec41470_3400_1_2221 p r ec41470_3400_1_1809 ec41470_3400_1_1930 Bool.true Bool.true (ec41470_3400_1_3743 p r ec41470_3400_1_1804 Bool.true (nat_lit 44879052799) (ec41470_3400_1_2569 p r (ec41470_3400_1_3742 p r h))) (ec41470_3400_1_3458 p r (ec41470_3400_1_3743 p r ec41470_3400_1_1617 Bool.false (nat_lit 44879052799) (ec41470_3400_1_3391 p r h_1)))))))))))))))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec41470_3400_1_511 p) (ec41470_3400_1_3738 p r)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 90886812) ec41470_3400_1_560 (ec41470_3400_1_1806 p r) (Nat.add ec41470_3400_1_1881 ec41470_3400_1_1978) (ec41470_3400_1_2590 p r (ec41470_3400_1_2475 p r (ec41470_3400_1_2401 p r (ec41470_3400_1_2418 p r (ec41470_3400_1_1846 p r ec41470_3400_1_1192 Bool.false (nat_lit 3199) (ec41470_3400_1_2413 p r (ec41470_3400_1_605 p (ec41470_3400_1_3744 p r) (ec41470_3400_1_2087 p) (ec41470_3400_1_3341 p r (ec41470_3400_1_3731_q842 p r (ec41470_3400_1_3725_q842 p r (ec41470_3400_1_3697 p r (ec41470_3400_1_3683 p r (ec41470_3400_1_2193 p r ec41470_3400_1_1786 ec41470_3400_1_1946 Bool.true Bool.true (ec41470_3400_1_3745 p r ec41470_3400_1_1784 Bool.true (nat_lit 22439526399) (ec41470_3400_1_2558 p r (ec41470_3400_1_3742 p r h))) (ec41470_3400_1_3448 p r (ec41470_3400_1_3745 p r ec41470_3400_1_1761 Bool.true (nat_lit 419430399) (ec41470_3400_1_2713 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_q842 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec41470_3400_1_511 p) (ec41470_3400_1_3744 p r) (ec41470_3400_1_2088 p) h_1))))))))))))))))) ((by decide +kernel))

private theorem ec41470_3400_1_3747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p)) (ec41470_3400_1_3746 p r)

private theorem ec41470_3400_1_3748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p) → And (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p)) (ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p)) (ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p)) (ec41470_3400_1_3747 p r)

private theorem ec41470_3400_1_3749_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_3400_1_25 (ec41470_3400_1_569 p r) (ec41470_3400_1_1205 p)) (ec41470_3400_1_25 ec41470_3400_1_129 (ec41470_3400_1_1205 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3748 p r (ec41470_3400_1_2286 p)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3749_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3749_q842_oai
