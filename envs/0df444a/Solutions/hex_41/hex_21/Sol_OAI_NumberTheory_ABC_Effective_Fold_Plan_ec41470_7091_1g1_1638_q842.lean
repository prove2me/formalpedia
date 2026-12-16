-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_1638_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:53:21.366723+00:00
-- url     : https://prove2.me/submissions/0f8cab7d-1236-4379-887b-30a3c48e37d2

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
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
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
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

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

private theorem ec41470_3400_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).2

private theorem ec41470_3400_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).2

private theorem ec41470_3400_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_66 p).2.2

private theorem ec41470_3400_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).2

private theorem ec41470_3400_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (ec41470_3400_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_87 p)

private theorem ec41470_3400_1_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113

private theorem ec41470_3400_1_225 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_510 p))) (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_519 p).1

private theorem ec41470_3400_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1_16 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1_466 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1_16 p) (ec41470_3400_1_466 p) (ec41470_3400_1_124 p).2.1

private theorem ec41470_3400_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_477 (ec41470_3400_1_156 p)) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_477 (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_3400_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_536 p) (ec41470_3400_1_0 p)

private theorem ec41470_3400_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_198 p ec41470_3400_1_113 ((by decide +kernel))).2.1 (ec41470_3400_1_888 p)

private theorem ec41470_3400_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_513 p) (ec41470_3400_1_156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_514 p) (ec41470_3400_1_513 p) (ec41470_3400_1_975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_513 p) (ec41470_3400_1_514 p) (ec41470_3400_1_203 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_156 p) (ec41470_3400_1_513 p) (ec41470_3400_1_628 p))

private theorem ec41470_3400_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1_638 p) ((by decide +kernel))).1 (ec41470_3400_1_1619 p)

private theorem ec41470_4531_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_4531_1_33 p)

private theorem ec41470_4531_1_65 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 512) (nat_lit 9) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_4531_1_99 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_4531_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_33 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_4531_1_33 p) → @LE.le Real Real.instLE (ec41470_4531_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_53 p ec41470_4531_1_28 ((by decide +kernel))).2

private theorem ec41470_4531_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_4531_1_105 ec41470_4531_1_30) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_4531_1_30) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_4531_1_30) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_4531_1_105 ec41470_4531_1_30 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_4531_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_4531_1_108 (ec41470_4531_1_120 p)) (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_4531_1_108 (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 512))

private theorem ec41470_4531_1_274 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_4531_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_276 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_35 ec41470_4531_1_259 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_279 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_4531_1_35 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259

private theorem ec41470_4531_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_2 ec41470_4531_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276

private theorem ec41470_4531_1_543 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_4531_1_35 ec41470_4531_1_259 (Nat.add ec41470_4531_1_88 ec41470_4531_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 (nat_lit 0) (ec41470_4531_1_51 ec41470_4531_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_4531_1_275) (ec41470_4531_1_274 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_4531_1_275 ec41470_4531_1_88 ec41470_4531_1_106 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_4531_1_275 ec41470_4531_1_75 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_4531_1_275 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_48 (nat_lit 0) ec41470_4531_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_4531_1_275) (ec41470_4531_1_279 (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4531_1_430) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_4531_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_4531_1_48) ec41470_4531_1_186 ec41470_4531_1_68 ec41470_4531_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_4531_1_275 ec41470_4531_1_48 ec41470_4531_1_59 (nat_lit 10000000000) (ec41470_4531_1_274 (nat_lit 1) ec41470_4531_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_4531_1_430)) (ec41470_4531_1_279 ec41470_4531_1_2 ec41470_4531_1_186 ec41470_4531_1_77 ec41470_4531_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_4531_1_186 ec41470_4531_1_48 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_4531_1_154)))

private theorem ec41470_4531_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_4531_1_33 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_4531_1_186 (ec41470_4531_1_33 p) ec41470_4531_1_543 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_4531_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_4531_1_33 p) ec41470_4531_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_4531_1_99 p).1 (ec41470_4531_1_545 p)

private theorem ec41470_4531_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_238 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_4531_1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 512) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_4531_1_238 p) (ec41470_4531_1_120 p) Bool.false (nat_lit 512) (nat_lit 1) (ec41470_4531_1_231 p) ((by decide +kernel))).1 (ec41470_4531_1_547 p)

private theorem ec41470_7091_1g1_4 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@Eq Real (@OAI.NumberTheory.ABC.Effective.Fold.Plan.start p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 512) (@instOfNatAtLeastTwo Real (nat_lit 512) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 511) (instOfNatNat (nat_lit 511))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 196) (instOfNatNat (nat_lit 196)))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r

private theorem ec41470_7091_1g1_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_7091_1g1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_7091_1g1_33 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_6 p).1

private theorem ec41470_7091_1g1_34 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_7091_1g1_4 p r).2

private theorem ec41470_7091_1g1_35 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_6 p).2

private theorem ec41470_7091_1g1_38 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_7091_1g1_34 p r).1

private theorem ec41470_7091_1g1_41 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_35 p).2

private theorem ec41470_7091_1g1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_7091_1g1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7091_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_2 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_2 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_2 p))) (@LE.le Real Real.instLE (ec41470_7091_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7091_1g1_2 p)

private theorem ec41470_7091_1g1_55 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec41470_7091_1g1_57 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_41 p).2.2

private theorem ec41470_7091_1g1_79 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_57 p).2

private theorem ec41470_7091_1g1_80 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_57 p).1

private theorem ec41470_7091_1g1_88 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec41470_7091_1g1_55 (nat_lit 8)

private theorem ec41470_7091_1g1_92 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_79 p).1

private theorem ec41470_7091_1g1_100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) n)) (@LT.lt Real Real.instLT (ec41470_7091_1g1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_7091_1g1_65 p)

private theorem ec41470_7091_1g1_101 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_7091_1g1_84 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7091_1g1_84 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1g1_84

private theorem ec41470_7091_1g1_105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_62 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_62 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_62 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_62 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_62 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_62 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_62 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_62 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_7091_1g1_62 p)

private theorem ec41470_7091_1g1_114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_7091_1g1_65 p)

private theorem ec41470_7091_1g1_131 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_7091_1g1_138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_7091_1g1_61)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_7091_1g1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_7091_1g1_61

private theorem ec41470_7091_1g1_149 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1g1_122) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec41470_7091_1g1_122

private theorem ec41470_7091_1g1_164 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1g1_122) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec41470_7091_1g1_122

private theorem ec41470_7091_1g1_165 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1g1_122) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec41470_7091_1g1_122

private theorem ec41470_7091_1g1_171 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1g1_122) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec41470_7091_1g1_122 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec41470_7091_1g1_122

private theorem ec41470_7091_1g1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_7091_1g1_122), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 s ec41470_7091_1g1_122 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec41470_7091_1g1_122

private theorem ec41470_7091_1g1_184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_8 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LT.lt Real Real.instLT (ec41470_7091_1g1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_8 p r) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1g1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_8 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_8 p r) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_8 p r) → @LE.le Real Real.instLE (ec41470_7091_1g1_8 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_8 p r)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_8 p r)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1g1_78 p) (ec41470_7091_1g1_8 p r)

private theorem ec41470_7091_1g1_226 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_7091_1g1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1g1_56)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1g1_56)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1g1_56)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1g1_56) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_43 p ec41470_7091_1g1_56 ((by decide +kernel))

private theorem ec41470_7091_1g1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1g1_56)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1g1_56)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_7091_1g1_56) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_227 p).2

private theorem ec41470_7091_1g1_232 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_7091_1g1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_68)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_68) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_114 p ec41470_7091_1g1_68 ((by decide +kernel))).2

private theorem ec41470_7091_1g1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_52)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_52) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_114 p ec41470_7091_1g1_52 ((by decide +kernel))).2

private theorem ec41470_7091_1g1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_69)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_69)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_69) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_114 p ec41470_7091_1g1_69 ((by decide +kernel))).2

private theorem ec41470_7091_1g1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_54)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_54)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_65 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_65 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_54) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_114 p ec41470_7091_1g1_54 ((by decide +kernel))).2

private theorem ec41470_7091_1g1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_280 p).2.1

private theorem ec41470_7091_1g1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_281 p).2.1

private theorem ec41470_7091_1g1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_69)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_7091_1g1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_282 p).2.1

private theorem ec41470_7091_1g1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1g1_330 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_7091_1g1_330 p))) (ec41470_7091_1g1_330 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7091_1g1_330 p)

private theorem ec41470_7091_1g1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1g1_327 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_7091_1g1_327 p)

private theorem ec41470_7091_1g1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1g1_331 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_7091_1g1_331 p))) (ec41470_7091_1g1_331 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7091_1g1_331 p)

private theorem ec41470_7091_1g1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1g1_330 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_337 p).1

private theorem ec41470_7091_1g1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_7091_1g1_331 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_344 p).1

private theorem ec41470_7091_1g1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7091_1g1_328 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_328 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_328 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_328 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_328 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1g1_328 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_328 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_328 p))) (@LE.le Real Real.instLE (ec41470_7091_1g1_328 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1g1_328 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7091_1g1_328 p)

private theorem ec41470_7091_1g1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LT.lt Real Real.instLT (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_307 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_307 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)

private theorem ec41470_7091_1g1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_73 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_307 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_307 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_307 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_307 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_374 p).2.2.2.2

private theorem ec41470_7091_1g1_396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_7091_1g1_311 ec41470_7091_1g1_60) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_7091_1g1_60) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_7091_1g1_60) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_7091_1g1_311 ec41470_7091_1g1_60 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_7091_1g1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_7091_1g1_28 p)) (@Nat.cast Real Real.instNatCast (ec41470_7091_1g1_315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_7091_1g1_28 p) (ec41470_7091_1g1_315 p) (ec41470_7091_1g1_79 p).2.1

private theorem ec41470_7091_1g1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7091_1g1_314 (ec41470_7091_1g1_93 p)) (ec41470_7091_1g1_93 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1g1_314 (ec41470_7091_1g1_93 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_7091_1g1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_424 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_424 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_424 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_424 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p))) (@LE.le Real Real.instLE (ec41470_7091_1g1_424 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_7091_1g1_424 p)

private theorem ec41470_7091_1g1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_424 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_424 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_424 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p))) (@LE.le Real Real.instLE (ec41470_7091_1g1_424 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_7091_1g1_424 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_439 p).2

private theorem ec41470_7091_1g1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1g1_472 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_472 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_7091_1g1_472 p)

private theorem ec41470_7091_1g1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414

private theorem ec41470_7091_1g1_482 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414

private theorem ec41470_7091_1g1_485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414

private theorem ec41470_7091_1g1_486 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 ec41470_7091_1g1_104 ec41470_7091_1g1_414 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414

private theorem ec41470_7091_1g1_490 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_487 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1g1_487

private theorem ec41470_7091_1g1_492 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1g1_487

private theorem ec41470_7091_1g1_496 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_487 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_487 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1g1_487

private theorem ec41470_7091_1g1_504 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463

private theorem ec41470_7091_1g1_505 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463

private theorem ec41470_7091_1g1_507 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463 ec41470_7091_1g1_72 ec41470_7091_1g1_463 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463

private theorem ec41470_7091_1g1_516 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1g1_506

private theorem ec41470_7091_1g1_519 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_506 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_506 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1g1_506

private theorem ec41470_7091_1g1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_7091_1g1_310 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_7091_1g1_96 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1g1_310 p) (ec41470_7091_1g1_96 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_7091_1g1_101 (ec41470_7091_1g1_96 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_7091_1g1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_7091_1g1_313 (ec41470_7091_1g1_329 p)) (ec41470_7091_1g1_329 p) Bool.false (nat_lit 512) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1g1_313 (ec41470_7091_1g1_329 p) Bool.false (nat_lit 512) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 512))

private theorem ec41470_7091_1g1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_327 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_365 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_327 p) → @LT.lt Real Real.instLT (ec41470_7091_1g1_365 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_327 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_365 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_327 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1g1_365 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_327 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_365 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_327 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_365 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_327 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_365 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_327 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_365 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_327 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_327 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_365 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_365 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_365 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_327 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_365 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)

private theorem ec41470_7091_1g1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LT.lt Real Real.instLT (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_420 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_420 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)

private theorem ec41470_7091_1g1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_299 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_299 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_420 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_420 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_420 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_420 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_543 p).2.2.2.2

private theorem ec41470_7091_1g1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_346 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_7091_1g1_348 p) (ec41470_7091_1g1_33 p)

private theorem ec41470_7091_1g1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p)

private theorem ec41470_7091_1g1_558 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 ec41470_7091_1g1_156 ec41470_7091_1g1_509 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509

private theorem ec41470_7091_1g1_559 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509

private theorem ec41470_7091_1g1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_76 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p)

private theorem ec41470_7091_1g1_561 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509

private theorem ec41470_7091_1g1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_76 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p)

private theorem ec41470_7091_1g1_564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509

private theorem ec41470_7091_1g1_565 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_557 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1g1_557

private theorem ec41470_7091_1g1_566 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1g1_557

private theorem ec41470_7091_1g1_568 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_557 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_557 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1g1_557

private theorem ec41470_7091_1g1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_555 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_7091_1g1_555 p)

private theorem ec41470_7091_1g1_570 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1g1_557

private theorem ec41470_7091_1g1_571 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_557 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_557 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_557 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1g1_557

private theorem ec41470_7091_1g1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1g1_555 p)

private theorem ec41470_7091_1g1_574 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528

private theorem ec41470_7091_1g1_575 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528

private theorem ec41470_7091_1g1_576 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530

private theorem ec41470_7091_1g1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 ec41470_7091_1g1_107 ec41470_7091_1g1_530 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530

private theorem ec41470_7091_1g1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 ec41470_7091_1g1_116 ec41470_7091_1g1_528 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528

private theorem ec41470_7091_1g1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528

private theorem ec41470_7091_1g1_581 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530

private theorem ec41470_7091_1g1_583 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530

private theorem ec41470_7091_1g1_585 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1g1_584

private theorem ec41470_7091_1g1_586 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_582 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1g1_582

private theorem ec41470_7091_1g1_587 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_584 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1g1_584

private theorem ec41470_7091_1g1_588 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_584 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_584 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1g1_584

private theorem ec41470_7091_1g1_589 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_582 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1g1_582

private theorem ec41470_7091_1g1_591 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546

private theorem ec41470_7091_1g1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546 ec41470_7091_1g1_75 ec41470_7091_1g1_546 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546

private theorem ec41470_7091_1g1_594 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546

private theorem ec41470_7091_1g1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p)

private theorem ec41470_7091_1g1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_119 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p)

private theorem ec41470_7091_1g1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_119 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p)

private theorem ec41470_7091_1g1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p)

private theorem ec41470_7091_1g1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_597 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_597 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1g1_597 p)

private theorem ec41470_7091_1g1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_597 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_597 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1g1_597 p)

private theorem ec41470_7091_1g1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_597 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_597 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1g1_597 p)

private theorem ec41470_7091_1g1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_555 p) ec41470_7091_1g1_191 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_555 p) (Nat.mul (Nat.succ n) ec41470_7091_1g1_191) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1g1_555 p) ec41470_7091_1g1_191

private theorem ec41470_7091_1g1_624 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1g1_454) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_7091_1g1_454 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_7091_1g1_396

private theorem ec41470_7091_1g1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_62 p) ec41470_7091_1g1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_105 p ec41470_7091_1g1_61 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_343 p) (ec41470_7091_1g1_62 p) (ec41470_7091_1g1_347 p) (ec41470_7091_1g1_32 p))

private theorem ec41470_7091_1g1_633 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_84) ec41470_7091_1g1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1g1_84)) (Nat.mul n ec41470_7091_1g1_203) :=
  ec41470_7091_1g1_570 ec41470_7091_1g1_84 ec41470_7091_1g1_203

private theorem ec41470_7091_1g1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_610 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_610 p) → @LT.lt Real Real.instLT (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_610 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_610 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_610 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_610 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_610 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_610 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_610 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_610 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_78 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_78 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_78 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_78 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)

private theorem ec41470_7091_1g1_637 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_122 d) :=
  ec41470_7091_1g1_165 ec41470_7091_1g1_609

private theorem ec41470_7091_1g1_638 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_122 d) :=
  ec41470_7091_1g1_149 ec41470_7091_1g1_609

private theorem ec41470_7091_1g1_640 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609 ec41470_7091_1g1_122 ec41470_7091_1g1_609 :=
  ec41470_7091_1g1_181 ec41470_7091_1g1_609

private theorem ec41470_7091_1g1_643 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609 d t :=
  ec41470_7091_1g1_164 ec41470_7091_1g1_609

private theorem ec41470_7091_1g1_645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1g1_641

private theorem ec41470_7091_1g1_646 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_641 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_7091_1g1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_7091_1g1_641

private theorem ec41470_7091_1g1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_164 (ec41470_7091_1g1_619 p)

private theorem ec41470_7091_1g1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_181 (ec41470_7091_1g1_619 p)

private theorem ec41470_7091_1g1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_122 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_165 (ec41470_7091_1g1_619 p)

private theorem ec41470_7091_1g1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_122 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_149 (ec41470_7091_1g1_619 p)

private theorem ec41470_7091_1g1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1g1_650 p)

private theorem ec41470_7091_1g1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_650 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1g1_650 p)

private theorem ec41470_7091_1g1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_555 p) ec41470_7091_1g1_265 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_555 p) ec41470_7091_1g1_308 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_555 p) (Nat.add ec41470_7091_1g1_265 ec41470_7091_1g1_308) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1g1_555 p) ec41470_7091_1g1_265 ec41470_7091_1g1_308

private theorem ec41470_7091_1g1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LT.lt Real Real.instLT (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_572 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_444 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_572 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_444 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)

private theorem ec41470_7091_1g1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_572 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_572 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_7091_1g1_444 p) → @LE.le Real Real.instLE (ec41470_7091_1g1_444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_572 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_444 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_572 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_444 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_702 p).2.2.2.2

private theorem ec41470_7091_1g1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p)

private theorem ec41470_7091_1g1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_158 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p)

private theorem ec41470_7091_1g1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p)

private theorem ec41470_7091_1g1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_158 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p)

private theorem ec41470_7091_1g1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_712 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_712 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1g1_712 p)

private theorem ec41470_7091_1g1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_712 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_712 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1g1_712 p)

private theorem ec41470_7091_1g1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1g1_712 p)

private theorem ec41470_7091_1g1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1g1_712 p)

private theorem ec41470_7091_1g1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_712 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_712 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1g1_712 p)

private theorem ec41470_7091_1g1_748 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 ec41470_7091_1g1_66 ec41470_7091_1g1_316 :=
  ec41470_7091_1g1_485 ec41470_7091_1g1_66 ec41470_7091_1g1_37 ec41470_7091_1g1_316 ec41470_7091_1g1_486

private theorem ec41470_7091_1g1_771 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463 ec41470_7091_1g1_30 ec41470_7091_1g1_221 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463 ec41470_7091_1g1_30 ec41470_7091_1g1_324 ec41470_7091_1g1_221 ec41470_7091_1g1_507

private theorem ec41470_7091_1g1_810 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 ec41470_7091_1g1_112 ec41470_7091_1g1_417 :=
  ec41470_7091_1g1_561 ec41470_7091_1g1_112 ec41470_7091_1g1_37 ec41470_7091_1g1_417 ec41470_7091_1g1_558

private theorem ec41470_7091_1g1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p)) (ec41470_7091_1g1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_76 ec41470_7091_1g1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_560 p ec41470_7091_1g1_17 (ec41470_7091_1g1_93 p) (ec41470_7091_1g1_466 p) (ec41470_7091_1g1_556 p)

private theorem ec41470_7091_1g1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) ec41470_7091_1g1_17 (ec41470_7091_1g1_466 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) ec41470_7091_1g1_17 (ec41470_7091_1g1_93 p) (ec41470_7091_1g1_466 p) (ec41470_7091_1g1_556 p)

private theorem ec41470_7091_1g1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_78 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_228 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_7091_1g1_54) (ec41470_7091_1g1_78 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_7091_1g1_54 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_303 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_7091_1g1_43 p ec41470_7091_1g1_47 ((by decide +kernel))).2.1 (ec41470_7091_1g1_553 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_7091_1g1_303 p) (ec41470_7091_1g1_35 p).1))) (ec41470_7091_1g1_41 p).1

private theorem ec41470_7091_1g1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 ec41470_7091_1g1_48 ec41470_7091_1g1_469 :=
  ec41470_7091_1g1_583 ec41470_7091_1g1_48 ec41470_7091_1g1_36 ec41470_7091_1g1_469 ec41470_7091_1g1_577

private theorem ec41470_7091_1g1_826 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 ec41470_7091_1g1_51 ec41470_7091_1g1_467 :=
  ec41470_7091_1g1_575 ec41470_7091_1g1_51 ec41470_7091_1g1_39 ec41470_7091_1g1_467 ec41470_7091_1g1_578

private theorem ec41470_7091_1g1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 ec41470_7091_1g1_22 ec41470_7091_1g1_188 :=
  ec41470_7091_1g1_485 ec41470_7091_1g1_22 ec41470_7091_1g1_39 ec41470_7091_1g1_188 ec41470_7091_1g1_748

private theorem ec41470_7091_1g1_838 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546 ec41470_7091_1g1_3 ec41470_7091_1g1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546 ec41470_7091_1g1_3 ec41470_7091_1g1_454 ec41470_7091_1g1_211 ec41470_7091_1g1_593

private theorem ec41470_7091_1g1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) ec41470_7091_1g1_67 (ec41470_7091_1g1_339 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_598 p ec41470_7091_1g1_67 (ec41470_7091_1g1_352 p) (ec41470_7091_1g1_339 p) (ec41470_7091_1g1_601 p)

private theorem ec41470_7091_1g1_859 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609 ec41470_7091_1g1_50 ec41470_7091_1g1_317 :=
  ec41470_7091_1g1_643 ec41470_7091_1g1_50 ec41470_7091_1g1_471 ec41470_7091_1g1_317 ec41470_7091_1g1_640

private theorem ec41470_7091_1g1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) ec41470_7091_1g1_50 (ec41470_7091_1g1_332 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_648 p ec41470_7091_1g1_50 ec41470_7091_1g1_471 (ec41470_7091_1g1_332 p) (ec41470_7091_1g1_649 p)

private theorem ec41470_7091_1g1_876 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 ec41470_7091_1g1_58 ec41470_7091_1g1_318 :=
  ec41470_7091_1g1_561 ec41470_7091_1g1_58 ec41470_7091_1g1_42 ec41470_7091_1g1_318 ec41470_7091_1g1_810

private theorem ec41470_7091_1g1_887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_76 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_562 p (nat_lit 1) (ec41470_7091_1g1_424 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_7091_1g1_816 p)

private theorem ec41470_7091_1g1_892 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 ec41470_7091_1g1_23 ec41470_7091_1g1_220 :=
  ec41470_7091_1g1_575 ec41470_7091_1g1_23 ec41470_7091_1g1_324 ec41470_7091_1g1_220 ec41470_7091_1g1_826

private theorem ec41470_7091_1g1_893 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 ec41470_7091_1g1_16 ec41470_7091_1g1_192 :=
  ec41470_7091_1g1_583 ec41470_7091_1g1_16 ec41470_7091_1g1_324 ec41470_7091_1g1_192 ec41470_7091_1g1_825

private theorem ec41470_7091_1g1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_93 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_325 p) (ec41470_7091_1g1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_325 p) (ec41470_7091_1g1_631 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1g1_325 p) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_138 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1g1_93 p) (ec41470_7091_1g1_325 p) (ec41470_7091_1g1_409 p))

private theorem ec41470_7091_1g1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) ec41470_7091_1g1_12 ec41470_7091_1g1_199 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_598 p ec41470_7091_1g1_12 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_199 (ec41470_7091_1g1_841 p)

private theorem ec41470_7091_1g1_914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) ec41470_7091_1g1_113 ec41470_7091_1g1_547 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_710 p ec41470_7091_1g1_113 (ec41470_7091_1g1_352 p) ec41470_7091_1g1_547 (ec41470_7091_1g1_713 p)

private theorem ec41470_7091_1g1_935 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 ec41470_7091_1g1_609 ec41470_7091_1g1_14 ec41470_7091_1g1_206 :=
  ec41470_7091_1g1_643 ec41470_7091_1g1_14 ec41470_7091_1g1_42 ec41470_7091_1g1_206 ec41470_7091_1g1_859

private theorem ec41470_7091_1g1_938 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 ec41470_7091_1g1_11 ec41470_7091_1g1_195 :=
  ec41470_7091_1g1_561 ec41470_7091_1g1_11 ec41470_7091_1g1_36 ec41470_7091_1g1_195 ec41470_7091_1g1_876

private theorem ec41470_7091_1g1_940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_7091_1g1_122 (ec41470_7091_1g1_619 p) ec41470_7091_1g1_14 ec41470_7091_1g1_206 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_648 p ec41470_7091_1g1_14 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_206 (ec41470_7091_1g1_862 p)

private theorem ec41470_7091_1g1_963 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_156 (nat_lit 1)) :=
  ec41470_7091_1g1_564 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_7091_1g1_938

private theorem ec41470_7091_1g1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20752756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20752756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20752756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_371 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)

private theorem ec41470_7091_1g1_966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)

private theorem ec41470_7091_1g1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20752756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20752756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20752756) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)

private theorem ec41470_7091_1g1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20752756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20752756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20752756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_371 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)

private theorem ec41470_7091_1g1_970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_363 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)

private theorem ec41470_7091_1g1_973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)

private theorem ec41470_7091_1g1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)

private theorem ec41470_7091_1g1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1g1_968 p)

private theorem ec41470_7091_1g1_983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 90886812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 90886812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 90886812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_363 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)

private theorem ec41470_7091_1g1_984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1g1_972 p r)

private theorem ec41470_7091_1g1_998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) ec41470_7091_1g1_64 ec41470_7091_1g1_349 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_710 p ec41470_7091_1g1_64 ec41470_7091_1g1_324 ec41470_7091_1g1_349 (ec41470_7091_1g1_914 p)

private theorem ec41470_7091_1g1_999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_324 ec41470_7091_1g1_418 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1g1_324) (Nat.mul n ec41470_7091_1g1_418) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_986 p r ec41470_7091_1g1_324 ec41470_7091_1g1_418

private theorem ec41470_7091_1g1_1000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) ec41470_7091_1g1_324 ec41470_7091_1g1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1g1_324) (Nat.mul n ec41470_7091_1g1_429) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_978 p ec41470_7091_1g1_324 ec41470_7091_1g1_429

private theorem ec41470_7091_1g1_1015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) ec41470_7091_1g1_31 ec41470_7091_1g1_207 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_710 p ec41470_7091_1g1_31 ec41470_7091_1g1_135 ec41470_7091_1g1_207 (ec41470_7091_1g1_998 p)

private theorem ec41470_7091_1g1_1024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p)) ec41470_7091_1g1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_158 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_711 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_7091_1g1_1015 p)

private theorem ec41470_7091_1g1_1026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_555 p) (Nat.add ec41470_7091_1g1_209 ec41470_7091_1g1_111) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1g1_555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec41470_7091_1g1_93 p)) (ec41470_7091_1g1_424 p) ec41470_7091_1g1_209 ec41470_7091_1g1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1g1_555 p) (ec41470_7091_1g1_93 p) ec41470_7091_1g1_180 (nat_lit 8) (ec41470_7091_1g1_562 p ec41470_7091_1g1_17 (ec41470_7091_1g1_93 p) (ec41470_7091_1g1_466 p) (ec41470_7091_1g1_556 p))) (ec41470_7091_1g1_560 p (nat_lit 1) (ec41470_7091_1g1_424 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_7091_1g1_816 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1g1_424 p) (ec41470_7091_1g1_93 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_7091_1g1_416 p))

private theorem ec41470_7091_1g1_1046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_335 (ec41470_7091_1g1_946 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_335 ec41470_7091_1g1_37 (ec41470_7091_1g1_946 p) (ec41470_7091_1g1_966 p)

private theorem ec41470_7091_1g1_1047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_336 (ec41470_7091_1g1_947 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_336 ec41470_7091_1g1_37 (ec41470_7091_1g1_947 p r) (ec41470_7091_1g1_974 p r)

private theorem ec41470_7091_1g1_1057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_554 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_472 p) (ec41470_7091_1g1_365 p) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_7091_1g1_400 p (ec41470_7091_1g1_472 p)) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_662 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_472 p) (ec41470_7091_1g1_447 p) (ec41470_7091_1g1_544 p) (ec41470_7091_1g1_662 p) (ec41470_7091_1g1_338 p) (ec41470_7091_1g1_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_7091_1g1_327 p) ec41470_7091_1g1_84 (ec41470_7091_1g1_544 p) (ec41470_7091_1g1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_7091_1g1_544 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_7091_1g1_472 p) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_544 p) (ec41470_7091_1g1_447 p) (ec41470_7091_1g1_662 p) (ec41470_7091_1g1_480 p) (ec41470_7091_1g1_338 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_544 p) ec41470_7091_1g1_84 (ec41470_7091_1g1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_7091_1g1_544 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_7091_1g1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1g1_472 p) (ec41470_7091_1g1_365 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_7091_1g1_101 (ec41470_7091_1g1_365 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_7091_1g1_1060 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_454 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_7091_1g1_75 ec41470_7091_1g1_546 (Nat.add ec41470_7091_1g1_230 ec41470_7091_1g1_305) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_454 (nat_lit 0) (ec41470_7091_1g1_97 ec41470_7091_1g1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_7091_1g1_595) (ec41470_7091_1g1_591 ec41470_7091_1g1_3 ec41470_7091_1g1_454 ec41470_7091_1g1_211 ec41470_7091_1g1_593) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1g1_595 ec41470_7091_1g1_230 ec41470_7091_1g1_305 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1g1_595 ec41470_7091_1g1_174 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1g1_595 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_84 (nat_lit 0) ec41470_7091_1g1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_7091_1g1_595) (ec41470_7091_1g1_594 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_7091_1g1_838) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1g1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_7091_1g1_84) ec41470_7091_1g1_454 ec41470_7091_1g1_162 ec41470_7091_1g1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_7091_1g1_595 ec41470_7091_1g1_84 ec41470_7091_1g1_108 (nat_lit 10000000000) (ec41470_7091_1g1_591 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_7091_1g1_838)) (ec41470_7091_1g1_594 ec41470_7091_1g1_3 ec41470_7091_1g1_454 ec41470_7091_1g1_211 ec41470_7091_1g1_593) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_7091_1g1_454 ec41470_7091_1g1_84 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_7091_1g1_396)))

private theorem ec41470_7091_1g1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_65 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_454 (ec41470_7091_1g1_65 p) ec41470_7091_1g1_1060 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_7091_1g1_1063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_7091_1g1_454) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_7091_1g1_65 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_7091_1g1_454 (ec41470_7091_1g1_65 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_7091_1g1_1060

private theorem ec41470_7091_1g1_1064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_280 p).1 (ec41470_7091_1g1_1062 p)

private theorem ec41470_7091_1g1_1065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_7091_1g1_65 p) ec41470_7091_1g1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_281 p).1 (ec41470_7091_1g1_1062 p)

private theorem ec41470_7091_1g1_1066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_8 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_8 p r) (ec41470_7091_1g1_1064 p) (ec41470_7091_1g1_38 p r)

private theorem ec41470_7091_1g1_1068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_310 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_96 p) (ec41470_7091_1g1_310 p) ((ec41470_7091_1g1_53 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_65 p) (ec41470_7091_1g1_2 p) (ec41470_7091_1g1_1062 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1g1_2 p) (ec41470_7091_1g1_65 p) (ec41470_7091_1g1_92 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1g1_310 p) (ec41470_7091_1g1_96 p) (ec41470_7091_1g1_520 p))

private theorem ec41470_7091_1g1_1069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_365 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_538 p).1 (ec41470_7091_1g1_631 p) ((ec41470_7091_1g1_353 p).2.1 ((ec41470_7091_1g1_283 p).1 (ec41470_7091_1g1_1062 p)))

private theorem ec41470_7091_1g1_1072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_323 (ec41470_7091_1g1_907 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_323 ec41470_7091_1g1_471 (ec41470_7091_1g1_907 p) (ec41470_7091_1g1_1046 p)

private theorem ec41470_7091_1g1_1073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_319 (ec41470_7091_1g1_909 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_319 ec41470_7091_1g1_471 (ec41470_7091_1g1_909 p r) (ec41470_7091_1g1_1047 p r)

private theorem ec41470_7091_1g1_1082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_306 (ec41470_7091_1g1_884 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_306 ec41470_7091_1g1_44 (ec41470_7091_1g1_884 p) (ec41470_7091_1g1_1072 p)

private theorem ec41470_7091_1g1_1083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_309 (ec41470_7091_1g1_886 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_309 ec41470_7091_1g1_42 (ec41470_7091_1g1_886 p r) (ec41470_7091_1g1_1073 p r)

private theorem ec41470_7091_1g1_1086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129613021868987143743129365971923701374287923200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129613021868987143743129365971923701374287923200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129613021868987143743129365971923701374287923200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)

private theorem ec41470_7091_1g1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)

private theorem ec41470_7091_1g1_1088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129613021868987143743129365971923701374287923200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129613021868987143743129365971923701374287923200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129613021868987143743129365971923701374287923200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)

private theorem ec41470_7091_1g1_1089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129613021868987143743129365971923701374287923200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129613021868987143743129365971923701374287923200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129613021868987143743129365971923701374287923200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)

private theorem ec41470_7091_1g1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1g1_1090 p r)

private theorem ec41470_7091_1g1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_84 ec41470_7091_1g1_675 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_7091_1g1_84) (Nat.mul n ec41470_7091_1g1_675) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1100 p r ec41470_7091_1g1_84 ec41470_7091_1g1_675

private theorem ec41470_7091_1g1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_294 (ec41470_7091_1g1_850 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_294 (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_850 p) (ec41470_7091_1g1_1082 p)

private theorem ec41470_7091_1g1_1105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_296 (ec41470_7091_1g1_865 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_296 ec41470_7091_1g1_39 (ec41470_7091_1g1_865 p r) (ec41470_7091_1g1_1083 p r)

private theorem ec41470_7091_1g1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_267 (ec41470_7091_1g1_843 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_267 ec41470_7091_1g1_42 (ec41470_7091_1g1_843 p) (ec41470_7091_1g1_1104 p)

private theorem ec41470_7091_1g1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)) ec41470_7091_1g1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_363 ec41470_7091_1g1_277) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_971 p r ec41470_7091_1g1_277 ec41470_7091_1g1_36 (ec41470_7091_1g1_851 p r) (ec41470_7091_1g1_1105 p r)

private theorem ec41470_7091_1g1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_277 (ec41470_7091_1g1_851 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_277 ec41470_7091_1g1_36 (ec41470_7091_1g1_851 p r) (ec41470_7091_1g1_1105 p r)

private theorem ec41470_7091_1g1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_78 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_635 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_554 p) (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_1069 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_554 p) (ec41470_7091_1g1_1057 p))) (ec41470_7091_1g1_824 p)

private theorem ec41470_7091_1g1_1111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_307 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_374 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_658 p) (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_1110 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_658 p) (ec41470_7091_1g1_80 p))) ((ec41470_7091_1g1_231 p).1 (ec41470_7091_1g1_553 p))

private theorem ec41470_7091_1g1_1112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_261 (ec41470_7091_1g1_831 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_261 ec41470_7091_1g1_39 (ec41470_7091_1g1_831 p) (ec41470_7091_1g1_1107 p)

private theorem ec41470_7091_1g1_1113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_257 (ec41470_7091_1g1_833 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_257 (ec41470_7091_1g1_352 p) (ec41470_7091_1g1_833 p r) (ec41470_7091_1g1_1109 p r)

private theorem ec41470_7091_1g1_1115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) ec41470_7091_1g1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_371 ec41470_7091_1g1_210) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_965 p ec41470_7091_1g1_210 ec41470_7091_1g1_36 (ec41470_7091_1g1_799 p) (ec41470_7091_1g1_1112 p)

private theorem ec41470_7091_1g1_1116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_210 (ec41470_7091_1g1_799 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_210 ec41470_7091_1g1_36 (ec41470_7091_1g1_799 p) (ec41470_7091_1g1_1112 p)

private theorem ec41470_7091_1g1_1117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_216 (ec41470_7091_1g1_800 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_216 (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_800 p) (ec41470_7091_1g1_1113 p r)

private theorem ec41470_7091_1g1_1118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_178 (ec41470_7091_1g1_776 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_178 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_776 p) (ec41470_7091_1g1_1116 p)

private theorem ec41470_7091_1g1_1119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (ec41470_7091_1g1_120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_371 ec41470_7091_1g1_178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_965 p ec41470_7091_1g1_178 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_776 p) (ec41470_7091_1g1_1116 p)

private theorem ec41470_7091_1g1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)) (ec41470_7091_1g1_120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_363 ec41470_7091_1g1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_971 p r ec41470_7091_1g1_166 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_777 p) (ec41470_7091_1g1_1117 p r)

private theorem ec41470_7091_1g1_1121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_166 (ec41470_7091_1g1_777 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_166 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_777 p) (ec41470_7091_1g1_1117 p r)

private theorem ec41470_7091_1g1_1122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_299 p) (ec41470_7091_1g1_420 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_543 p).1 (ec41470_7091_1g1_1068 p) (ec41470_7091_1g1_1111 p)

private theorem ec41470_7091_1g1_1123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) ec41470_7091_1g1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_371 ec41470_7091_1g1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_965 p ec41470_7091_1g1_102 ec41470_7091_1g1_324 (ec41470_7091_1g1_721 p) (ec41470_7091_1g1_1118 p)

private theorem ec41470_7091_1g1_1124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_102 (ec41470_7091_1g1_721 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_102 ec41470_7091_1g1_324 (ec41470_7091_1g1_721 p) (ec41470_7091_1g1_1118 p)

private theorem ec41470_7091_1g1_1125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_371 ec41470_7091_1g1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_969 p ec41470_7091_1g1_102 ec41470_7091_1g1_324 (ec41470_7091_1g1_721 p) (ec41470_7091_1g1_1118 p)

private theorem ec41470_7091_1g1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_110 (ec41470_7091_1g1_620 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_110 (ec41470_7091_1g1_540 p) (ec41470_7091_1g1_620 p) (ec41470_7091_1g1_1121 p r)

private theorem ec41470_7091_1g1_1127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_70 (ec41470_7091_1g1_612 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_70 (ec41470_7091_1g1_351 p) (ec41470_7091_1g1_612 p) (ec41470_7091_1g1_1124 p)

private theorem ec41470_7091_1g1_1128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_363 ec41470_7091_1g1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_983 p r ec41470_7091_1g1_77 ec41470_7091_1g1_324 (ec41470_7091_1g1_483 p) (ec41470_7091_1g1_1126 p r)

private theorem ec41470_7091_1g1_1129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r)) ec41470_7091_1g1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_363 ec41470_7091_1g1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_971 p r ec41470_7091_1g1_77 ec41470_7091_1g1_324 (ec41470_7091_1g1_483 p) (ec41470_7091_1g1_1126 p r)

private theorem ec41470_7091_1g1_1130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_77 (ec41470_7091_1g1_483 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_77 ec41470_7091_1g1_324 (ec41470_7091_1g1_483 p) (ec41470_7091_1g1_1126 p r)

private theorem ec41470_7091_1g1_1132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) ec41470_7091_1g1_20 ec41470_7091_1g1_223 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_967 p ec41470_7091_1g1_20 (ec41470_7091_1g1_539 p) ec41470_7091_1g1_223 (ec41470_7091_1g1_1127 p)

private theorem ec41470_7091_1g1_1133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) ec41470_7091_1g1_1 ec41470_7091_1g1_189 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_980 p r ec41470_7091_1g1_1 (ec41470_7091_1g1_351 p) ec41470_7091_1g1_189 (ec41470_7091_1g1_1130 p r)

private theorem ec41470_7091_1g1_1134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_7091_1g1_572 p) (ec41470_7091_1g1_444 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_7091_1g1_702 p).1 (ec41470_7091_1g1_1122 p) ((ec41470_7091_1g1_443 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) ec41470_7091_1g1_442 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_424 p) (nat_lit 0) ec41470_7091_1g1_121 (ec41470_7091_1g1_569 p) (ec41470_7091_1g1_887 p) (nat_lit 0) ((by decide +kernel)) (ec41470_7091_1g1_693 p Bool.true Bool.false (ec41470_7091_1g1_615 p Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1g1_555 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_93 p) (nat_lit 0) ec41470_7091_1g1_170 (ec41470_7091_1g1_573 p) (ec41470_7091_1g1_815 p) (ec41470_7091_1g1_899 p))) (ec41470_7091_1g1_1026 p))))

private theorem ec41470_7091_1g1_1135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_666 (ec41470_7091_1g1_1084 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_666 (ec41470_7091_1g1_464 p) (ec41470_7091_1g1_1084 p r) (ec41470_7091_1g1_1087 p r)

private theorem ec41470_7091_1g1_1136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_557 (Nat.add ec41470_7091_1g1_426 ec41470_7091_1g1_690) (Bool.or Bool.true Bool.true) :=
  ec41470_7091_1g1_571 ec41470_7091_1g1_426 ec41470_7091_1g1_690 Bool.true Bool.true (ec41470_7091_1g1_568 ec41470_7091_1g1_401 Bool.true (nat_lit 12799) (ec41470_7091_1g1_565 ec41470_7091_1g1_125 ec41470_7091_1g1_95 ec41470_7091_1g1_238 ec41470_7091_1g1_275 (ec41470_7091_1g1_633 (nat_lit 69) ec41470_7091_1g1_963) (ec41470_7091_1g1_566 ec41470_7091_1g1_36 ec41470_7091_1g1_233 (nat_lit 100) (ec41470_7091_1g1_559 ec41470_7091_1g1_11 ec41470_7091_1g1_36 ec41470_7091_1g1_195 ec41470_7091_1g1_876)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec41470_7091_1g1_107 ec41470_7091_1g1_530 (Nat.add ec41470_7091_1g1_358 ec41470_7091_1g1_388) ec41470_7091_1g1_125 ec41470_7091_1g1_95 (Nat.mul (nat_lit 69) ec41470_7091_1g1_148) (Nat.mul (nat_lit 100) ec41470_7091_1g1_239) (ec41470_7091_1g1_586 ec41470_7091_1g1_84 ec41470_7091_1g1_148 (nat_lit 69) (ec41470_7091_1g1_581 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_7091_1g1_893)) (ec41470_7091_1g1_589 ec41470_7091_1g1_36 ec41470_7091_1g1_239 (nat_lit 100) (ec41470_7091_1g1_576 ec41470_7091_1g1_48 ec41470_7091_1g1_36 ec41470_7091_1g1_469 ec41470_7091_1g1_577)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1g1_582 ec41470_7091_1g1_358 ec41470_7091_1g1_388 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1g1_582 ec41470_7091_1g1_125 ec41470_7091_1g1_340 ec41470_7091_1g1_200 ec41470_7091_1g1_256 (ec41470_7091_1g1_589 ec41470_7091_1g1_84 ec41470_7091_1g1_150 (nat_lit 69) (ec41470_7091_1g1_576 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_7091_1g1_893)) (ec41470_7091_1g1_586 ec41470_7091_1g1_324 ec41470_7091_1g1_224 (nat_lit 100) (ec41470_7091_1g1_581 ec41470_7091_1g1_16 ec41470_7091_1g1_324 ec41470_7091_1g1_192 ec41470_7091_1g1_825)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1g1_582 ec41470_7091_1g1_362 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1g1_582 ec41470_7091_1g1_324 ec41470_7091_1g1_36 ec41470_7091_1g1_193 ec41470_7091_1g1_244 (ec41470_7091_1g1_576 ec41470_7091_1g1_16 ec41470_7091_1g1_324 ec41470_7091_1g1_192 ec41470_7091_1g1_825) (ec41470_7091_1g1_581 ec41470_7091_1g1_48 ec41470_7091_1g1_36 ec41470_7091_1g1_469 ec41470_7091_1g1_577) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec41470_7091_1g1_571 ec41470_7091_1g1_456 ec41470_7091_1g1_545 Bool.true Bool.false (ec41470_7091_1g1_568 ec41470_7091_1g1_435 Bool.true (nat_lit 99) (ec41470_7091_1g1_565 ec41470_7091_1g1_128 ec41470_7091_1g1_99 ec41470_7091_1g1_246 ec41470_7091_1g1_312 (ec41470_7091_1g1_633 (nat_lit 20493) ec41470_7091_1g1_963) (ec41470_7091_1g1_566 ec41470_7091_1g1_37 ec41470_7091_1g1_291 (nat_lit 1280) (ec41470_7091_1g1_559 ec41470_7091_1g1_112 ec41470_7091_1g1_37 ec41470_7091_1g1_417 ec41470_7091_1g1_558)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec41470_7091_1g1_104 ec41470_7091_1g1_414 (Nat.add ec41470_7091_1g1_391 ec41470_7091_1g1_411) ec41470_7091_1g1_128 ec41470_7091_1g1_99 (Nat.mul (nat_lit 20493) ec41470_7091_1g1_172) (Nat.mul (nat_lit 1280) ec41470_7091_1g1_236) (ec41470_7091_1g1_490 ec41470_7091_1g1_84 ec41470_7091_1g1_172 (nat_lit 20493) (ec41470_7091_1g1_481 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_7091_1g1_837)) (ec41470_7091_1g1_492 ec41470_7091_1g1_37 ec41470_7091_1g1_236 (nat_lit 1280) (ec41470_7091_1g1_482 ec41470_7091_1g1_66 ec41470_7091_1g1_37 ec41470_7091_1g1_316 ec41470_7091_1g1_486)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1g1_487 ec41470_7091_1g1_391 ec41470_7091_1g1_411 Bool.true Bool.false (ec41470_7091_1g1_496 ec41470_7091_1g1_361 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1g1_487 ec41470_7091_1g1_128 ec41470_7091_1g1_91 ec41470_7091_1g1_213 ec41470_7091_1g1_237 (ec41470_7091_1g1_492 ec41470_7091_1g1_84 ec41470_7091_1g1_173 (nat_lit 20493) (ec41470_7091_1g1_482 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_7091_1g1_837)) (ec41470_7091_1g1_490 ec41470_7091_1g1_39 ec41470_7091_1g1_215 (nat_lit 12800) (ec41470_7091_1g1_481 ec41470_7091_1g1_22 ec41470_7091_1g1_39 ec41470_7091_1g1_188 ec41470_7091_1g1_748)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec41470_7091_1g1_116 ec41470_7091_1g1_528 (Nat.add ec41470_7091_1g1_395 ec41470_7091_1g1_422) ec41470_7091_1g1_128 ec41470_7091_1g1_91 (Nat.mul (nat_lit 20493) ec41470_7091_1g1_155) (Nat.mul (nat_lit 12800) ec41470_7091_1g1_249) (ec41470_7091_1g1_587 ec41470_7091_1g1_84 ec41470_7091_1g1_155 (nat_lit 20493) (ec41470_7091_1g1_574 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_7091_1g1_892)) (ec41470_7091_1g1_585 ec41470_7091_1g1_39 ec41470_7091_1g1_249 (nat_lit 12800) (ec41470_7091_1g1_580 ec41470_7091_1g1_51 ec41470_7091_1g1_39 ec41470_7091_1g1_467 ec41470_7091_1g1_578)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1g1_584 ec41470_7091_1g1_395 ec41470_7091_1g1_422 Bool.true Bool.false (ec41470_7091_1g1_588 ec41470_7091_1g1_368 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1g1_584 ec41470_7091_1g1_125 ec41470_7091_1g1_340 ec41470_7091_1g1_208 ec41470_7091_1g1_251 (ec41470_7091_1g1_585 ec41470_7091_1g1_84 ec41470_7091_1g1_168 (nat_lit 69) (ec41470_7091_1g1_580 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_7091_1g1_892)) (ec41470_7091_1g1_587 ec41470_7091_1g1_324 ec41470_7091_1g1_217 (nat_lit 100) (ec41470_7091_1g1_574 ec41470_7091_1g1_23 ec41470_7091_1g1_324 ec41470_7091_1g1_220 ec41470_7091_1g1_826)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec41470_7091_1g1_588 ec41470_7091_1g1_397 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec41470_7091_1g1_584 ec41470_7091_1g1_333 ec41470_7091_1g1_87 ec41470_7091_1g1_260 ec41470_7091_1g1_276 (ec41470_7091_1g1_585 ec41470_7091_1g1_324 ec41470_7091_1g1_187 (nat_lit 594) (ec41470_7091_1g1_580 ec41470_7091_1g1_23 ec41470_7091_1g1_324 ec41470_7091_1g1_220 ec41470_7091_1g1_826)) (ec41470_7091_1g1_587 ec41470_7091_1g1_39 ec41470_7091_1g1_235 (nat_lit 256) (ec41470_7091_1g1_574 ec41470_7091_1g1_51 ec41470_7091_1g1_39 ec41470_7091_1g1_467 ec41470_7091_1g1_578)) ec41470_7091_1g1_232)))))) (ec41470_7091_1g1_496 ec41470_7091_1g1_380 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1g1_487 ec41470_7091_1g1_85 ec41470_7091_1g1_37 ec41470_7091_1g1_255 ec41470_7091_1g1_254 (ec41470_7091_1g1_492 ec41470_7091_1g1_39 ec41470_7091_1g1_222 (nat_lit 10) (ec41470_7091_1g1_482 ec41470_7091_1g1_22 ec41470_7091_1g1_39 ec41470_7091_1g1_188 ec41470_7091_1g1_748)) (ec41470_7091_1g1_481 ec41470_7091_1g1_66 ec41470_7091_1g1_37 ec41470_7091_1g1_316 ec41470_7091_1g1_486) ec41470_7091_1g1_131)))))) (ec41470_7091_1g1_568 ec41470_7091_1g1_535 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1g1_557 ec41470_7091_1g1_212 ec41470_7091_1g1_42 ec41470_7091_1g1_431 ec41470_7091_1g1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_7091_1g1_557 ec41470_7091_1g1_98 ec41470_7091_1g1_37 ec41470_7091_1g1_272 ec41470_7091_1g1_289 (ec41470_7091_1g1_570 ec41470_7091_1g1_36 ec41470_7091_1g1_248 (nat_lit 10) (ec41470_7091_1g1_564 ec41470_7091_1g1_11 ec41470_7091_1g1_36 ec41470_7091_1g1_195 ec41470_7091_1g1_876)) (ec41470_7091_1g1_564 ec41470_7091_1g1_112 ec41470_7091_1g1_37 ec41470_7091_1g1_417 ec41470_7091_1g1_558)) (ec41470_7091_1g1_559 ec41470_7091_1g1_58 ec41470_7091_1g1_42 ec41470_7091_1g1_318 ec41470_7091_1g1_810) ec41470_7091_1g1_226)))

private theorem ec41470_7091_1g1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_768 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_679 ec41470_7091_1g1_768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_679 ec41470_7091_1g1_768 Bool.false Bool.false (ec41470_7091_1g1_979 p ec41470_7091_1g1_668 Bool.false (nat_lit 57599) (ec41470_7091_1g1_976 p ec41470_7091_1g1_471 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_522 ec41470_7091_1g1_452 (ec41470_7091_1g1_969 p ec41470_7091_1g1_323 ec41470_7091_1g1_471 (ec41470_7091_1g1_907 p) (ec41470_7091_1g1_1046 p)) (ec41470_7091_1g1_1119 p) (ec41470_7091_1g1_1063 p)))

private theorem ec41470_7091_1g1_1138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_639 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_672 ec41470_7091_1g1_639) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_672 ec41470_7091_1g1_639 Bool.false Bool.false (ec41470_7091_1g1_979 p ec41470_7091_1g1_665 Bool.false (nat_lit 3199) (ec41470_7091_1g1_975 p (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_163 p) ec41470_7091_1g1_498 ec41470_7091_1g1_459 (ec41470_7091_1g1_969 p ec41470_7091_1g1_294 (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_850 p) (ec41470_7091_1g1_1082 p)) (ec41470_7091_1g1_978 p (ec41470_7091_1g1_120 p) ec41470_7091_1g1_452 (nat_lit 196) (ec41470_7091_1g1_1119 p)) (ec41470_7091_1g1_287 p)))

private theorem ec41470_7091_1g1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7091_1g1_36 ec41470_7091_1g1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_413 ec41470_7091_1g1_495) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_988 p r ec41470_7091_1g1_324 ec41470_7091_1g1_36 ec41470_7091_1g1_413 ec41470_7091_1g1_495 (ec41470_7091_1g1_1128 p r) (ec41470_7091_1g1_1108 p r)

private theorem ec41470_7091_1g1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_413 ec41470_7091_1g1_495) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1139 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7091_1g1_1141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_352 p) (ec41470_7091_1g1_160 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_468 ec41470_7091_1g1_475) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_988 p r (ec41470_7091_1g1_160 p) (ec41470_7091_1g1_352 p) ec41470_7091_1g1_468 ec41470_7091_1g1_475 (ec41470_7091_1g1_987 p r (ec41470_7091_1g1_120 p) ec41470_7091_1g1_453 (nat_lit 300) (ec41470_7091_1g1_983 p r ec41470_7091_1g1_166 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_777 p) (ec41470_7091_1g1_1117 p r))) (ec41470_7091_1g1_971 p r ec41470_7091_1g1_257 (ec41470_7091_1g1_352 p) (ec41470_7091_1g1_833 p r) (ec41470_7091_1g1_1109 p r))

private theorem ec41470_7091_1g1_1142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_468 ec41470_7091_1g1_475) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1141 p r (ec41470_7091_1g1_286 p)

private theorem ec41470_7091_1g1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_7091_1g1_333 ec41470_7091_1g1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_427 ec41470_7091_1g1_515) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_984 p r ec41470_7091_1g1_333 ec41470_7091_1g1_87 ec41470_7091_1g1_427 ec41470_7091_1g1_515 (ec41470_7091_1g1_987 p r ec41470_7091_1g1_324 ec41470_7091_1g1_413 (nat_lit 594) (ec41470_7091_1g1_1128 p r)) (ec41470_7091_1g1_986 p r ec41470_7091_1g1_39 ec41470_7091_1g1_502 (nat_lit 256) (ec41470_7091_1g1_971 p r ec41470_7091_1g1_296 ec41470_7091_1g1_39 (ec41470_7091_1g1_865 p r) (ec41470_7091_1g1_1083 p r)))

private theorem ec41470_7091_1g1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_427 ec41470_7091_1g1_515) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1143 p r ec41470_7091_1g1_232

private theorem ec41470_7091_1g1_1145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_351 p) ec41470_7091_1g1_36) (Nat.add ec41470_7091_1g1_403 ec41470_7091_1g1_495) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_990 p r (ec41470_7091_1g1_351 p) ec41470_7091_1g1_36 ec41470_7091_1g1_403 ec41470_7091_1g1_495 (ec41470_7091_1g1_971 p r ec41470_7091_1g1_1 (ec41470_7091_1g1_351 p) ec41470_7091_1g1_189 (ec41470_7091_1g1_1130 p r)) (ec41470_7091_1g1_1108 p r)

private theorem ec41470_7091_1g1_1146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ (nat_lit 2748799)) ec41470_7091_1g1_634) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_992 p r ec41470_7091_1g1_634 Bool.false (nat_lit 2748799) (ec41470_7091_1g1_1140 p r)

private theorem ec41470_7091_1g1_1148 :
    @LT.lt Real Real.instLT ec41470_7091_1g1_140 ec41470_7091_1g1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec41470_7091_1g1_156 ec41470_7091_1g1_509 (Nat.add ec41470_7091_1g1_426 ec41470_7091_1g1_690) ec41470_7091_1g1_140 ec41470_7091_1g1_89 (Nat.mul (nat_lit 5865) ec41470_7091_1g1_205) (Nat.mul (nat_lit 256) ec41470_7091_1g1_279) (ec41470_7091_1g1_566 ec41470_7091_1g1_84 ec41470_7091_1g1_205 (nat_lit 5865) (ec41470_7091_1g1_559 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_7091_1g1_938)) (ec41470_7091_1g1_570 ec41470_7091_1g1_42 ec41470_7091_1g1_279 (nat_lit 256) (ec41470_7091_1g1_564 ec41470_7091_1g1_58 ec41470_7091_1g1_42 ec41470_7091_1g1_318 ec41470_7091_1g1_810)) (nat_lit 499) ((by decide +kernel)) ec41470_7091_1g1_1136

private theorem ec41470_7091_1g1_1149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_7091_1g1_42 ec41470_7091_1g1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_691 ec41470_7091_1g1_488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_973 p ec41470_7091_1g1_212 ec41470_7091_1g1_42 ec41470_7091_1g1_691 ec41470_7091_1g1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7091_1g1_968 p) ec41470_7091_1g1_98 ec41470_7091_1g1_37 ec41470_7091_1g1_474 ec41470_7091_1g1_533 (ec41470_7091_1g1_982 p ec41470_7091_1g1_36 ec41470_7091_1g1_461 (nat_lit 10) (ec41470_7091_1g1_969 p ec41470_7091_1g1_210 ec41470_7091_1g1_36 (ec41470_7091_1g1_799 p) (ec41470_7091_1g1_1112 p))) (ec41470_7091_1g1_969 p ec41470_7091_1g1_335 ec41470_7091_1g1_37 (ec41470_7091_1g1_946 p) (ec41470_7091_1g1_966 p))) (ec41470_7091_1g1_965 p ec41470_7091_1g1_267 ec41470_7091_1g1_42 (ec41470_7091_1g1_843 p) (ec41470_7091_1g1_1104 p))

private theorem ec41470_7091_1g1_1150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_691 ec41470_7091_1g1_488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1149 p ec41470_7091_1g1_226

private theorem ec41470_7091_1g1_1151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1g1_655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_992 p r ec41470_7091_1g1_655 Bool.false (nat_lit 3199) (ec41470_7091_1g1_1142 p r)

private theorem ec41470_7091_1g1_1152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_7091_1g1_36 ec41470_7091_1g1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_432 ec41470_7091_1g1_457) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_973 p ec41470_7091_1g1_324 ec41470_7091_1g1_36 ec41470_7091_1g1_432 ec41470_7091_1g1_457 (ec41470_7091_1g1_1125 p) (ec41470_7091_1g1_1115 p)

private theorem ec41470_7091_1g1_1153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_432 ec41470_7091_1g1_457) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1152 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7091_1g1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_462 ec41470_7091_1g1_437) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_984 p r (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_540 p) ec41470_7091_1g1_462 ec41470_7091_1g1_437 (ec41470_7091_1g1_983 p r ec41470_7091_1g1_216 (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_800 p) (ec41470_7091_1g1_1113 p r)) (ec41470_7091_1g1_971 p r ec41470_7091_1g1_110 (ec41470_7091_1g1_540 p) (ec41470_7091_1g1_620 p) (ec41470_7091_1g1_1121 p r))

private theorem ec41470_7091_1g1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ (nat_lit 10749)) ec41470_7091_1g1_660) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_992 p r ec41470_7091_1g1_660 Bool.false (nat_lit 10749) (ec41470_7091_1g1_1144 p r)

private theorem ec41470_7091_1g1_1156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_7091_1g1_333 ec41470_7091_1g1_87 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_446 ec41470_7091_1g1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_976 p ec41470_7091_1g1_333 ec41470_7091_1g1_87 ec41470_7091_1g1_446 ec41470_7091_1g1_491 (ec41470_7091_1g1_982 p ec41470_7091_1g1_324 ec41470_7091_1g1_432 (nat_lit 594) (ec41470_7091_1g1_1125 p)) (ec41470_7091_1g1_978 p ec41470_7091_1g1_39 ec41470_7091_1g1_476 (nat_lit 256) (ec41470_7091_1g1_965 p ec41470_7091_1g1_261 ec41470_7091_1g1_39 (ec41470_7091_1g1_831 p) (ec41470_7091_1g1_1107 p)))

private theorem ec41470_7091_1g1_1157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_446 ec41470_7091_1g1_491) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1156 p ec41470_7091_1g1_232

private theorem ec41470_7091_1g1_1158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.mul (Nat.succ (nat_lit 547199)) ec41470_7091_1g1_628) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_979 p ec41470_7091_1g1_628 Bool.false (nat_lit 547199) (ec41470_7091_1g1_1153 p)

private theorem ec41470_7091_1g1_1159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.mul (Nat.succ (nat_lit 57599)) ec41470_7091_1g1_780) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_979 p ec41470_7091_1g1_780 Bool.false (nat_lit 57599) (ec41470_7091_1g1_1150 p)

private theorem ec41470_7091_1g1_1160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_647 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_663 ec41470_7091_1g1_647) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_663 ec41470_7091_1g1_647 Bool.false Bool.false (ec41470_7091_1g1_1151 p r)

private theorem ec41470_7091_1g1_1161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.mul (Nat.succ (nat_lit 2249)) ec41470_7091_1g1_654) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_979 p ec41470_7091_1g1_654 Bool.false (nat_lit 2249) (ec41470_7091_1g1_1157 p)

private theorem ec41470_7091_1g1_1162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_641 (Nat.add ec41470_7091_1g1_190 ec41470_7091_1g1_262) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1g1_641 ec41470_7091_1g1_140 ec41470_7091_1g1_89 ec41470_7091_1g1_190 ec41470_7091_1g1_262 (ec41470_7091_1g1_645 ec41470_7091_1g1_84 ec41470_7091_1g1_175 (nat_lit 5865) (ec41470_7091_1g1_637 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_7091_1g1_935)) (ec41470_7091_1g1_646 ec41470_7091_1g1_42 ec41470_7091_1g1_198 (nat_lit 256) (ec41470_7091_1g1_638 ec41470_7091_1g1_14 ec41470_7091_1g1_42 ec41470_7091_1g1_206 ec41470_7091_1g1_859)) ec41470_7091_1g1_1148

private theorem ec41470_7091_1g1_1163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_879 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_667 ec41470_7091_1g1_879) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_667 ec41470_7091_1g1_879 Bool.false Bool.false (ec41470_7091_1g1_1155 p r)

private theorem ec41470_7091_1g1_1164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_972 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_74 p r) ec41470_7091_1g1_341) (Nat.add ec41470_7091_1g1_460 ec41470_7091_1g1_433) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_990 p r (ec41470_7091_1g1_74 p r) ec41470_7091_1g1_341 ec41470_7091_1g1_460 ec41470_7091_1g1_433 (ec41470_7091_1g1_971 p r ec41470_7091_1g1_216 (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_800 p) (ec41470_7091_1g1_1113 p r)) (ec41470_7091_1g1_999 p r (nat_lit 8) (ec41470_7091_1g1_1129 p r))

private theorem ec41470_7091_1g1_1165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_641 ec41470_7091_1g1_392 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_641 (Nat.add ec41470_7091_1g1_359 ec41470_7091_1g1_392) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_7091_1g1_641 ec41470_7091_1g1_359 ec41470_7091_1g1_392 Bool.true Bool.false ec41470_7091_1g1_1162

private theorem ec41470_7091_1g1_1166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_785 ec41470_7091_1g1_686) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_785 ec41470_7091_1g1_686 Bool.false Bool.false (ec41470_7091_1g1_1159 p)

private theorem ec41470_7091_1g1_1167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_734 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_661 ec41470_7091_1g1_734) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_661 ec41470_7091_1g1_734 Bool.false Bool.true (ec41470_7091_1g1_1161 p)

private theorem ec41470_7091_1g1_1168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1g1_351 p) (ec41470_7091_1g1_152 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_470 ec41470_7091_1g1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_973 p (ec41470_7091_1g1_152 p) (ec41470_7091_1g1_351 p) ec41470_7091_1g1_470 ec41470_7091_1g1_412 (ec41470_7091_1g1_982 p (ec41470_7091_1g1_120 p) ec41470_7091_1g1_449 (nat_lit 214) (ec41470_7091_1g1_969 p ec41470_7091_1g1_178 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_776 p) (ec41470_7091_1g1_1116 p))) (ec41470_7091_1g1_965 p ec41470_7091_1g1_70 (ec41470_7091_1g1_351 p) (ec41470_7091_1g1_612 p) (ec41470_7091_1g1_1124 p))

private theorem ec41470_7091_1g1_1169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_470 ec41470_7091_1g1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1168 p (ec41470_7091_1g1_285 p)

private theorem ec41470_7091_1g1_1170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_7091_1g1_641 (Nat.add ec41470_7091_1g1_359 ec41470_7091_1g1_392) (Bool.or Bool.true Bool.false) :=
  ec41470_7091_1g1_1165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_7091_1g1_641 ec41470_7091_1g1_369 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_7091_1g1_641 ec41470_7091_1g1_42 ec41470_7091_1g1_471 ec41470_7091_1g1_218 ec41470_7091_1g1_259 (ec41470_7091_1g1_637 ec41470_7091_1g1_14 ec41470_7091_1g1_42 ec41470_7091_1g1_206 ec41470_7091_1g1_859) (ec41470_7091_1g1_638 ec41470_7091_1g1_50 ec41470_7091_1g1_471 ec41470_7091_1g1_317 ec41470_7091_1g1_640) ec41470_7091_1g1_624))

private theorem ec41470_7091_1g1_1171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_462 ec41470_7091_1g1_437) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1154 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_7091_1g1_8 p r) (ec41470_7091_1g1_531 p) (ec41470_7091_1g1_34 p r).2.1 (ec41470_7091_1g1_1066 p r))

private theorem ec41470_7091_1g1_1172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1g1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_979 p ec41470_7091_1g1_622 Bool.false (nat_lit 3199) (ec41470_7091_1g1_1169 p)

private theorem ec41470_7091_1g1_1173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_351 p) (ec41470_7091_1g1_152 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_408 ec41470_7091_1g1_458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_991 p r (ec41470_7091_1g1_351 p) (ec41470_7091_1g1_152 p) ec41470_7091_1g1_408 ec41470_7091_1g1_458 (ec41470_7091_1g1_983 p r ec41470_7091_1g1_1 (ec41470_7091_1g1_351 p) ec41470_7091_1g1_189 (ec41470_7091_1g1_1130 p r)) (ec41470_7091_1g1_986 p r (ec41470_7091_1g1_120 p) ec41470_7091_1g1_445 (nat_lit 214) (ec41470_7091_1g1_1120 p r))

private theorem ec41470_7091_1g1_1174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_408 ec41470_7091_1g1_458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1173 p r (ec41470_7091_1g1_285 p)

private theorem ec41470_7091_1g1_1175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1g1_626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_992 p r ec41470_7091_1g1_626 Bool.false (nat_lit 3199) (ec41470_7091_1g1_1171 p r)

private theorem ec41470_7091_1g1_1176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_7091_1g1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_350 p) ec41470_7091_1g1_44) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_406 ec41470_7091_1g1_689) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_975 p (ec41470_7091_1g1_539 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_350 p) ec41470_7091_1g1_44) ec41470_7091_1g1_406 ec41470_7091_1g1_689 (ec41470_7091_1g1_969 p ec41470_7091_1g1_20 (ec41470_7091_1g1_539 p) ec41470_7091_1g1_223 (ec41470_7091_1g1_1127 p)) (ec41470_7091_1g1_970 p (ec41470_7091_1g1_350 p) ec41470_7091_1g1_44 ec41470_7091_1g1_499 ec41470_7091_1g1_514 (ec41470_7091_1g1_965 p ec41470_7091_1g1_294 (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_850 p) (ec41470_7091_1g1_1082 p)) (ec41470_7091_1g1_965 p ec41470_7091_1g1_306 ec41470_7091_1g1_44 (ec41470_7091_1g1_884 p) (ec41470_7091_1g1_1072 p)))

private theorem ec41470_7091_1g1_1177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1g1_614) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_992 p r ec41470_7091_1g1_614 Bool.false (nat_lit 3199) (ec41470_7091_1g1_1174 p r)

private theorem ec41470_7091_1g1_1178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_968 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_539 p) ec41470_7091_1g1_341) (Nat.add ec41470_7091_1g1_398 ec41470_7091_1g1_448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_970 p (ec41470_7091_1g1_539 p) ec41470_7091_1g1_341 ec41470_7091_1g1_398 ec41470_7091_1g1_448 (ec41470_7091_1g1_965 p ec41470_7091_1g1_20 (ec41470_7091_1g1_539 p) ec41470_7091_1g1_223 (ec41470_7091_1g1_1127 p)) (ec41470_7091_1g1_1000 p (nat_lit 8) (ec41470_7091_1g1_1123 p))

private theorem ec41470_7091_1g1_1179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_820 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_630 ec41470_7091_1g1_820) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_630 ec41470_7091_1g1_820 Bool.false Bool.false (ec41470_7091_1g1_1172 p)

private theorem ec41470_7091_1g1_1180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_659 (ec41470_7091_1g1_1081 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_659 (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_1081 p r) (ec41470_7091_1g1_1135 p r)

private theorem ec41470_7091_1g1_1181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_590 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_659) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_659 (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_1081 p r) (ec41470_7091_1g1_1135 p r)

private theorem ec41470_7091_1g1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_590 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_659) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_659 (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_1081 p r) (ec41470_7091_1g1_1135 p r)

private theorem ec41470_7091_1g1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_1147

private theorem ec41470_7091_1g1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1114 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1131 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1114 ec41470_7091_1g1_1131) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1114 ec41470_7091_1g1_1131

private theorem ec41470_7091_1g1_1185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1131 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1114 ec41470_7091_1g1_1131) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1184 p r Bool.true

private theorem ec41470_7091_1g1_1186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1131 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1114 ec41470_7091_1g1_1131) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1185 p r Bool.true

private theorem ec41470_7091_1g1_1187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_330 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1183 p r (ec41470_7091_1g1_330 p)

private theorem ec41470_7091_1g1_1188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_330 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1187 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r))

private theorem ec41470_7091_1g1_1189 :
    @LT.lt Real Real.instLT ec41470_7091_1g1_140 ec41470_7091_1g1_484 :=
  ec41470_7091_1g1_171 ec41470_7091_1g1_609 (Nat.add ec41470_7091_1g1_359 ec41470_7091_1g1_392) ec41470_7091_1g1_140 ec41470_7091_1g1_484 ec41470_7091_1g1_214 (Nat.mul (nat_lit 256) ec41470_7091_1g1_240) (ec41470_7091_1g1_646 ec41470_7091_1g1_84 ec41470_7091_1g1_179 (nat_lit 5865) (ec41470_7091_1g1_638 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_7091_1g1_935)) (ec41470_7091_1g1_645 ec41470_7091_1g1_471 ec41470_7091_1g1_240 (nat_lit 256) (ec41470_7091_1g1_637 ec41470_7091_1g1_50 ec41470_7091_1g1_471 ec41470_7091_1g1_317 ec41470_7091_1g1_640)) (nat_lit 0) ((by decide +kernel)) ec41470_7091_1g1_1170

private theorem ec41470_7091_1g1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_730 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_642 ec41470_7091_1g1_730) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_642 ec41470_7091_1g1_730 Bool.false Bool.true (ec41470_7091_1g1_1175 p r)

private theorem ec41470_7091_1g1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_330 p) ec41470_7091_1g1_791 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ n) (Nat.add ky ec41470_7091_1g1_791)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1188 p r ec41470_7091_1g1_791

private theorem ec41470_7091_1g1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_330 p) ec41470_7091_1g1_791 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r))) (Nat.mul (nat_lit 256) ec41470_7091_1g1_766) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1g1_766) ec41470_7091_1g1_791)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1191 p r (Nat.mul (nat_lit 256) ec41470_7091_1g1_766)

private theorem ec41470_7091_1g1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_819 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_623 ec41470_7091_1g1_819) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_623 ec41470_7091_1g1_819 Bool.false Bool.false (ec41470_7091_1g1_1177 p r)

private theorem ec41470_7091_1g1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1g1_125 ec41470_7091_1g1_340 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_404 ec41470_7091_1g1_451) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_981 p ec41470_7091_1g1_125 ec41470_7091_1g1_340 ec41470_7091_1g1_404 ec41470_7091_1g1_451 (ec41470_7091_1g1_982 p ec41470_7091_1g1_84 ec41470_7091_1g1_383 (nat_lit 69) (ec41470_7091_1g1_969 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20752756)) (ec41470_7091_1g1_1132 p))) (ec41470_7091_1g1_1000 p (nat_lit 100) (ec41470_7091_1g1_1123 p))

private theorem ec41470_7091_1g1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_404 ec41470_7091_1g1_451) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1194 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_7091_1g1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.mul (Nat.succ (nat_lit 18580)) ec41470_7091_1g1_607) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_979 p ec41470_7091_1g1_607 Bool.true (nat_lit 18580) (ec41470_7091_1g1_1195 p)

private theorem ec41470_7091_1g1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7091_1g1_125 ec41470_7091_1g1_340 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_405 ec41470_7091_1g1_428) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_989 p r ec41470_7091_1g1_125 ec41470_7091_1g1_340 ec41470_7091_1g1_405 ec41470_7091_1g1_428 (ec41470_7091_1g1_987 p r ec41470_7091_1g1_84 ec41470_7091_1g1_385 (nat_lit 69) (ec41470_7091_1g1_983 p r (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_7091_1g1_1133 p r))) (ec41470_7091_1g1_999 p r (nat_lit 100) (ec41470_7091_1g1_1129 p r))

private theorem ec41470_7091_1g1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_405 ec41470_7091_1g1_428) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1197 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_7091_1g1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_650 p) (Nat.add ec41470_7091_1g1_190 ec41470_7091_1g1_270) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1g1_650 p) ec41470_7091_1g1_140 ec41470_7091_1g1_484 ec41470_7091_1g1_190 ec41470_7091_1g1_270 (ec41470_7091_1g1_656 p ec41470_7091_1g1_84 ec41470_7091_1g1_175 (nat_lit 5865) (ec41470_7091_1g1_651 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_7091_1g1_940 p))) (ec41470_7091_1g1_657 p ec41470_7091_1g1_471 ec41470_7091_1g1_259 (nat_lit 256) (ec41470_7091_1g1_652 p ec41470_7091_1g1_50 ec41470_7091_1g1_471 (ec41470_7091_1g1_332 p) (ec41470_7091_1g1_649 p))) ec41470_7091_1g1_1189

private theorem ec41470_7091_1g1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_650 p) ec41470_7091_1g1_389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_650 p) (Nat.add ec41470_7091_1g1_381 ec41470_7091_1g1_389) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1g1_650 p) ec41470_7091_1g1_381 ec41470_7091_1g1_389 Bool.true Bool.false (ec41470_7091_1g1_1199 p)

private theorem ec41470_7091_1g1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_351 p)) (ec41470_7091_1g1_376 ec41470_7091_1g1_70) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20752756) ec41470_7091_1g1_371 (Nat.add (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) (Nat.mul (Nat.succ n) (Nat.add (ec41470_7091_1g1_376 ec41470_7091_1g1_70) (Nat.add ec41470_7091_1g1_398 ec41470_7091_1g1_448))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1g1_636 p) (ec41470_7091_1g1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p) (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) (ec41470_7091_1g1_636 p) (ec41470_7091_1g1_351 p) (Nat.add ec41470_7091_1g1_398 ec41470_7091_1g1_448) (ec41470_7091_1g1_376 ec41470_7091_1g1_70) (ec41470_7091_1g1_1178 p)

private theorem ec41470_7091_1g1_1202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_406 ec41470_7091_1g1_689) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1176 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7091_1g1_529 p) (ec41470_7091_1g1_329 p) Bool.false (nat_lit 512) (nat_lit 1) (ec41470_7091_1g1_526 p) ((by decide +kernel))).1 ((ec41470_7091_1g1_282 p).1 (ec41470_7091_1g1_1062 p)))

private theorem ec41470_7091_1g1_1203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ (nat_lit 91086)) ec41470_7091_1g1_603) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_992 p r ec41470_7091_1g1_603 Bool.true (nat_lit 91086) (ec41470_7091_1g1_1198 p r)

private theorem ec41470_7091_1g1_1204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_715 ec41470_7091_1g1_795) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_715 ec41470_7091_1g1_795 Bool.false Bool.false (ec41470_7091_1g1_992 p r ec41470_7091_1g1_703 Bool.false (nat_lit 275199) (ec41470_7091_1g1_988 p r ec41470_7091_1g1_42 ec41470_7091_1g1_471 ec41470_7091_1g1_511 ec41470_7091_1g1_525 (ec41470_7091_1g1_983 p r ec41470_7091_1g1_309 ec41470_7091_1g1_42 (ec41470_7091_1g1_886 p r) (ec41470_7091_1g1_1073 p r)) (ec41470_7091_1g1_971 p r ec41470_7091_1g1_319 ec41470_7091_1g1_471 (ec41470_7091_1g1_909 p r) (ec41470_7091_1g1_1047 p r)) ec41470_7091_1g1_624)) (ec41470_7091_1g1_992 p r ec41470_7091_1g1_792 Bool.false (nat_lit 275199) (ec41470_7091_1g1_988 p r ec41470_7091_1g1_212 ec41470_7091_1g1_42 ec41470_7091_1g1_704 ec41470_7091_1g1_518 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_98 ec41470_7091_1g1_37 ec41470_7091_1g1_501 ec41470_7091_1g1_532 (ec41470_7091_1g1_987 p r ec41470_7091_1g1_36 ec41470_7091_1g1_494 (nat_lit 10) (ec41470_7091_1g1_983 p r ec41470_7091_1g1_277 ec41470_7091_1g1_36 (ec41470_7091_1g1_851 p r) (ec41470_7091_1g1_1105 p r))) (ec41470_7091_1g1_983 p r ec41470_7091_1g1_336 ec41470_7091_1g1_37 (ec41470_7091_1g1_947 p r) (ec41470_7091_1g1_974 p r))) (ec41470_7091_1g1_971 p r ec41470_7091_1g1_309 ec41470_7091_1g1_42 (ec41470_7091_1g1_886 p r) (ec41470_7091_1g1_1073 p r)) ec41470_7091_1g1_226))

private theorem ec41470_7091_1g1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1g1_764) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_979 p ec41470_7091_1g1_764 Bool.false (nat_lit 3199) (ec41470_7091_1g1_1202 p)

private theorem ec41470_7091_1g1_1206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_728 ec41470_7091_1g1_678) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_728 ec41470_7091_1g1_678 Bool.false Bool.false (ec41470_7091_1g1_992 p r ec41470_7091_1g1_707 Bool.false (nat_lit 275199) (ec41470_7091_1g1_988 p r ec41470_7091_1g1_85 ec41470_7091_1g1_37 ec41470_7091_1g1_510 ec41470_7091_1g1_534 (ec41470_7091_1g1_987 p r ec41470_7091_1g1_39 ec41470_7091_1g1_503 (nat_lit 10) (ec41470_7091_1g1_983 p r ec41470_7091_1g1_296 ec41470_7091_1g1_39 (ec41470_7091_1g1_865 p r) (ec41470_7091_1g1_1083 p r))) (ec41470_7091_1g1_971 p r ec41470_7091_1g1_336 ec41470_7091_1g1_37 (ec41470_7091_1g1_947 p r) (ec41470_7091_1g1_974 p r)) ec41470_7091_1g1_131)) (ec41470_7091_1g1_992 p r ec41470_7091_1g1_669 Bool.false (nat_lit 275199) (ec41470_7091_1g1_984 p r ec41470_7091_1g1_471 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_521 ec41470_7091_1g1_445 (ec41470_7091_1g1_983 p r ec41470_7091_1g1_319 ec41470_7091_1g1_471 (ec41470_7091_1g1_909 p r) (ec41470_7091_1g1_1047 p r)) (ec41470_7091_1g1_1120 p r) (ec41470_7091_1g1_1063 p)))

private theorem ec41470_7091_1g1_1207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_864 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_847 ec41470_7091_1g1_864) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_847 ec41470_7091_1g1_864 Bool.false Bool.false (ec41470_7091_1g1_1206 p r)

private theorem ec41470_7091_1g1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1g1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_74 p r) ec41470_7091_1g1_341) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_478 ec41470_7091_1g1_629) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_984 p r (ec41470_7091_1g1_352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_74 p r) ec41470_7091_1g1_341) ec41470_7091_1g1_478 ec41470_7091_1g1_629 (ec41470_7091_1g1_983 p r ec41470_7091_1g1_257 (ec41470_7091_1g1_352 p) (ec41470_7091_1g1_833 p r) (ec41470_7091_1g1_1109 p r)) (ec41470_7091_1g1_1164 p r)

private theorem ec41470_7091_1g1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_464 p)) ec41470_7091_1g1_836 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_464 p))) (Nat.add ec41470_7091_1g1_834 ec41470_7091_1g1_836) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1096 p r (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_464 p) ec41470_7091_1g1_834 ec41470_7091_1g1_836 (ec41470_7091_1g1_1181 p r)

private theorem ec41470_7091_1g1_1210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_540 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_351 p) ec41470_7091_1g1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_436 ec41470_7091_1g1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_991 p r (ec41470_7091_1g1_540 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_351 p) ec41470_7091_1g1_36) ec41470_7091_1g1_436 ec41470_7091_1g1_627 (ec41470_7091_1g1_983 p r ec41470_7091_1g1_110 (ec41470_7091_1g1_540 p) (ec41470_7091_1g1_620 p) (ec41470_7091_1g1_1121 p r)) (ec41470_7091_1g1_1145 p r)

private theorem ec41470_7091_1g1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_650 p) (Nat.add ec41470_7091_1g1_381 ec41470_7091_1g1_389) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1200 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_7091_1g1_650 p) ec41470_7091_1g1_366 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1g1_650 p) ec41470_7091_1g1_471 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_240 ec41470_7091_1g1_198 (ec41470_7091_1g1_651 p ec41470_7091_1g1_50 ec41470_7091_1g1_471 (ec41470_7091_1g1_332 p) (ec41470_7091_1g1_649 p)) (ec41470_7091_1g1_652 p ec41470_7091_1g1_14 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_206 (ec41470_7091_1g1_862 p)) (ec41470_7091_1g1_1063 p)))

private theorem ec41470_7091_1g1_1212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1g1_140 (ec41470_7091_1g1_167 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_171 (ec41470_7091_1g1_619 p) (Nat.add ec41470_7091_1g1_381 ec41470_7091_1g1_389) ec41470_7091_1g1_140 (ec41470_7091_1g1_167 p) ec41470_7091_1g1_214 (Nat.mul (nat_lit 256) ec41470_7091_1g1_218) (ec41470_7091_1g1_657 p ec41470_7091_1g1_84 ec41470_7091_1g1_179 (nat_lit 5865) (ec41470_7091_1g1_652 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_7091_1g1_940 p))) (ec41470_7091_1g1_656 p (ec41470_7091_1g1_120 p) ec41470_7091_1g1_218 (nat_lit 256) (ec41470_7091_1g1_651 p ec41470_7091_1g1_14 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_206 (ec41470_7091_1g1_862 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_7091_1g1_1211 p)

private theorem ec41470_7091_1g1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_653 (ec41470_7091_1g1_1079 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_653 (ec41470_7091_1g1_733 p) (ec41470_7091_1g1_1079 p r) (ec41470_7091_1g1_1180 p r)

private theorem ec41470_7091_1g1_1214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_733 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_653) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_653 (ec41470_7091_1g1_733 p) (ec41470_7091_1g1_1079 p r) (ec41470_7091_1g1_1180 p r)

private theorem ec41470_7091_1g1_1215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_733 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_653) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_653 (ec41470_7091_1g1_733 p) (ec41470_7091_1g1_1079 p r) (ec41470_7091_1g1_1180 p r)

private theorem ec41470_7091_1g1_1216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_436 ec41470_7091_1g1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1210 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7091_1g1_531 p) (ec41470_7091_1g1_326 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_7091_1g1_304 (ec41470_7091_1g1_326 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_7091_1g1_1064 p))

private theorem ec41470_7091_1g1_1217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_597 p) (Nat.add ec41470_7091_1g1_202 ec41470_7091_1g1_245) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_7091_1g1_597 p) ec41470_7091_1g1_140 (ec41470_7091_1g1_167 p) ec41470_7091_1g1_202 ec41470_7091_1g1_245 (ec41470_7091_1g1_605 p ec41470_7091_1g1_84 ec41470_7091_1g1_154 (nat_lit 5865) (ec41470_7091_1g1_600 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_7091_1g1_901 p))) (ec41470_7091_1g1_604 p (ec41470_7091_1g1_120 p) ec41470_7091_1g1_197 (nat_lit 256) (ec41470_7091_1g1_599 p ec41470_7091_1g1_12 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_199 (ec41470_7091_1g1_841 p))) (ec41470_7091_1g1_1212 p)

private theorem ec41470_7091_1g1_1218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_597 p) (Nat.mul (Nat.succ (nat_lit 299)) ec41470_7091_1g1_364) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_606 p ec41470_7091_1g1_364 Bool.true (nat_lit 299) (ec41470_7091_1g1_1217 p)

private theorem ec41470_7091_1g1_1219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_597 p) ec41470_7091_1g1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_597 p) (Nat.add ec41470_7091_1g1_394 ec41470_7091_1g1_410) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_7091_1g1_597 p) ec41470_7091_1g1_394 ec41470_7091_1g1_410 Bool.true Bool.false (ec41470_7091_1g1_1218 p)

private theorem ec41470_7091_1g1_1220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_7091_1g1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_992 p r ec41470_7091_1g1_740 Bool.false (nat_lit 3199) (ec41470_7091_1g1_1216 p r)

private theorem ec41470_7091_1g1_1221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_755 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_745 ec41470_7091_1g1_755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_745 ec41470_7091_1g1_755 Bool.false Bool.false (ec41470_7091_1g1_1220 p r)

private theorem ec41470_7091_1g1_1222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_597 p) (Nat.add ec41470_7091_1g1_394 ec41470_7091_1g1_410) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1219 p (ec41470_7091_1g1_606 p ec41470_7091_1g1_384 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_7091_1g1_597 p) (ec41470_7091_1g1_160 p) (ec41470_7091_1g1_352 p) ec41470_7091_1g1_243 ec41470_7091_1g1_241 (ec41470_7091_1g1_605 p (ec41470_7091_1g1_120 p) ec41470_7091_1g1_204 (nat_lit 300) (ec41470_7091_1g1_600 p ec41470_7091_1g1_12 (ec41470_7091_1g1_120 p) ec41470_7091_1g1_199 (ec41470_7091_1g1_841 p))) (ec41470_7091_1g1_599 p ec41470_7091_1g1_67 (ec41470_7091_1g1_352 p) (ec41470_7091_1g1_339 p) (ec41470_7091_1g1_601 p)) (ec41470_7091_1g1_286 p)))

private theorem ec41470_7091_1g1_1223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_785 ec41470_7091_1g1_686) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1166 p (ec41470_7091_1g1_979 p ec41470_7091_1g1_674 Bool.false (nat_lit 3199) (ec41470_7091_1g1_975 p ec41470_7091_1g1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec41470_7091_1g1_36) ec41470_7091_1g1_517 ec41470_7091_1g1_479 (ec41470_7091_1g1_969 p ec41470_7091_1g1_306 ec41470_7091_1g1_44 (ec41470_7091_1g1_884 p) (ec41470_7091_1g1_1072 p)) (ec41470_7091_1g1_978 p ec41470_7091_1g1_36 ec41470_7091_1g1_457 (nat_lit 9) (ec41470_7091_1g1_1115 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 512) (nat_lit 9) (nat_lit 2) ((by decide +kernel)))))

private theorem ec41470_7091_1g1_1224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1g1_142 (ec41470_7091_1g1_377 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec41470_7091_1g1_119 (ec41470_7091_1g1_552 p) (Nat.add ec41470_7091_1g1_394 ec41470_7091_1g1_410) ec41470_7091_1g1_142 (ec41470_7091_1g1_377 p) (Nat.mul (nat_lit 439875) ec41470_7091_1g1_161) (Nat.mul (nat_lit 64) ec41470_7091_1g1_253) (ec41470_7091_1g1_604 p ec41470_7091_1g1_84 ec41470_7091_1g1_161 (nat_lit 439875) (ec41470_7091_1g1_599 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec41470_7091_1g1_901 p))) (ec41470_7091_1g1_605 p (ec41470_7091_1g1_352 p) ec41470_7091_1g1_253 (nat_lit 64) (ec41470_7091_1g1_600 p ec41470_7091_1g1_67 (ec41470_7091_1g1_352 p) (ec41470_7091_1g1_339 p) (ec41470_7091_1g1_601 p))) (nat_lit 3) ((by decide +kernel)) (ec41470_7091_1g1_1222 p)

private theorem ec41470_7091_1g1_1225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20752756) ec41470_7091_1g1_371 (Nat.add (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) (Nat.mul (Nat.succ n) (Nat.add (ec41470_7091_1g1_376 ec41470_7091_1g1_70) (Nat.add ec41470_7091_1g1_398 ec41470_7091_1g1_448))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1g1_636 p) (ec41470_7091_1g1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1201 p (ec41470_7091_1g1_969 p ec41470_7091_1g1_70 (ec41470_7091_1g1_351 p) (ec41470_7091_1g1_612 p) (ec41470_7091_1g1_1124 p))

private theorem ec41470_7091_1g1_1226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20752756) ec41470_7091_1g1_371 (Nat.add (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) (Nat.mul (Nat.succ (nat_lit 3199)) (Nat.add (ec41470_7091_1g1_376 ec41470_7091_1g1_70) (Nat.add ec41470_7091_1g1_398 ec41470_7091_1g1_448))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1g1_636 p) (ec41470_7091_1g1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1225 p (nat_lit 3199)

private theorem ec41470_7091_1g1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20752756) ec41470_7091_1g1_371 (ec41470_7091_1g1_957 p)) (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) Bool.true → @LT.lt Real Real.instLT (ec41470_7091_1g1_636 p) (ec41470_7091_1g1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1226 p ((by decide +kernel))

private theorem ec41470_7091_1g1_1228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_672 ec41470_7091_1g1_639) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1138 p (ec41470_7091_1g1_1158 p)

private theorem ec41470_7091_1g1_1229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_393 p r) ec41470_7091_1g1_684 → @LT.lt Real Real.instLT (ec41470_7091_1g1_733 p) (ec41470_7091_1g1_393 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_829 ec41470_7091_1g1_684) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r (ec41470_7091_1g1_733 p) (ec41470_7091_1g1_393 p r) ec41470_7091_1g1_829 ec41470_7091_1g1_684 (ec41470_7091_1g1_1215 p r)

private theorem ec41470_7091_1g1_1230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.add ec41470_7091_1g1_252 ec41470_7091_1g1_301) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_719 p ec41470_7091_1g1_142 (ec41470_7091_1g1_377 p) ec41470_7091_1g1_252 ec41470_7091_1g1_301 (ec41470_7091_1g1_717 p ec41470_7091_1g1_84 ec41470_7091_1g1_196 (nat_lit 439875) (ec41470_7091_1g1_714 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec41470_7091_1g1_1015 p))) (ec41470_7091_1g1_725 p (ec41470_7091_1g1_352 p) ec41470_7091_1g1_288 (nat_lit 64) (ec41470_7091_1g1_711 p ec41470_7091_1g1_113 (ec41470_7091_1g1_352 p) ec41470_7091_1g1_547 (ec41470_7091_1g1_713 p))) (ec41470_7091_1g1_1224 p)

private theorem ec41470_7091_1g1_1231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_663 ec41470_7091_1g1_647) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1160 p r (ec41470_7091_1g1_1146 p r)

private theorem ec41470_7091_1g1_1232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_7091_1g1_438) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_724 p ec41470_7091_1g1_438 Bool.true (nat_lit 9) (ec41470_7091_1g1_1230 p)

private theorem ec41470_7091_1g1_1233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) ec41470_7091_1g1_284 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.add ec41470_7091_1g1_455 ec41470_7091_1g1_284) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_722 p ec41470_7091_1g1_455 ec41470_7091_1g1_284 Bool.true Bool.true (ec41470_7091_1g1_1232 p)

private theorem ec41470_7091_1g1_1234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_425 ec41470_7091_1g1_618) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_425 ec41470_7091_1g1_618 Bool.true Bool.true (ec41470_7091_1g1_979 p ec41470_7091_1g1_407 Bool.true (nat_lit 1282088) (ec41470_7091_1g1_981 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_84 (nat_lit 0) ec41470_7091_1g1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1g1_968 p)) (ec41470_7091_1g1_965 p (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20752756)) (ec41470_7091_1g1_1132 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_7091_1g1_1196 p)

private theorem ec41470_7091_1g1_1235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.add ec41470_7091_1g1_455 ec41470_7091_1g1_284) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1233 p (ec41470_7091_1g1_724 p ec41470_7091_1g1_263 Bool.true (nat_lit 4370077) (ec41470_7091_1g1_719 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_84 (nat_lit 0) ec41470_7091_1g1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1g1_712 p)) (ec41470_7091_1g1_1024 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec41470_7091_1g1_1236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_421 ec41470_7091_1g1_611) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_421 ec41470_7091_1g1_611 Bool.true Bool.true (ec41470_7091_1g1_992 p r ec41470_7091_1g1_402 Bool.true (nat_lit 6285002) (ec41470_7091_1g1_989 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_84 (nat_lit 0) ec41470_7091_1g1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1g1_972 p r)) (ec41470_7091_1g1_971 p r (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 90886812)) (ec41470_7091_1g1_1133 p r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec41470_7091_1g1_1203 p r)

private theorem ec41470_7091_1g1_1237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_644 (ec41470_7091_1g1_1078 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_644 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_1078 p r) (ec41470_7091_1g1_1213 p r)

private theorem ec41470_7091_1g1_1238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_120 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_644) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_644 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_1078 p r) (ec41470_7091_1g1_1213 p r)

private theorem ec41470_7091_1g1_1239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_644) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_644 (ec41470_7091_1g1_120 p) (ec41470_7091_1g1_1078 p r) (ec41470_7091_1g1_1213 p r)

private theorem ec41470_7091_1g1_1240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_464 p))) (Nat.add ec41470_7091_1g1_834 ec41470_7091_1g1_836) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1209 p r (ec41470_7091_1g1_1089 p r ec41470_7091_1g1_666 (ec41470_7091_1g1_464 p) (ec41470_7091_1g1_1084 p r) (ec41470_7091_1g1_1087 p r))

private theorem ec41470_7091_1g1_1241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_679 ec41470_7091_1g1_768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1137 p (ec41470_7091_1g1_1205 p)

private theorem ec41470_7091_1g1_1242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1g1_120 p)) (Nat.mul (nat_lit 3) ec41470_7091_1g1_823) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1100 p r (ec41470_7091_1g1_120 p) ec41470_7091_1g1_823 (nat_lit 3) (ec41470_7091_1g1_1238 p r)

private theorem ec41470_7091_1g1_1243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 196) (ec41470_7091_1g1_120 p))) (Nat.mul (nat_lit 196) ec41470_7091_1g1_821) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_120 p) ec41470_7091_1g1_821 (nat_lit 196) (ec41470_7091_1g1_1239 p r)

private theorem ec41470_7091_1g1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_667 ec41470_7091_1g1_879) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1163 p r (ec41470_7091_1g1_1204 p r)

private theorem ec41470_7091_1g1_1245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_712 p) (Nat.add ec41470_7091_1g1_550 ec41470_7091_1g1_548) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_722 p ec41470_7091_1g1_550 ec41470_7091_1g1_548 Bool.true Bool.true (ec41470_7091_1g1_722 p ec41470_7091_1g1_300 ec41470_7091_1g1_440 Bool.false Bool.true (ec41470_7091_1g1_724 p ec41470_7091_1g1_268 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1g1_712 p) ec41470_7091_1g1_135 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_242 (nat_lit 0) (ec41470_7091_1g1_714 p ec41470_7091_1g1_31 ec41470_7091_1g1_135 ec41470_7091_1g1_207 (ec41470_7091_1g1_998 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_7091_1g1_712 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec41470_7091_1g1_135 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec41470_7091_1g1_724 p ec41470_7091_1g1_419 Bool.true (nat_lit 4095) (ec41470_7091_1g1_719 p ec41470_7091_1g1_342 ec41470_7091_1g1_133 ec41470_7091_1g1_293 ec41470_7091_1g1_258 (ec41470_7091_1g1_717 p ec41470_7091_1g1_324 ec41470_7091_1g1_269 (nat_lit 10) (ec41470_7091_1g1_714 p ec41470_7091_1g1_64 ec41470_7091_1g1_324 ec41470_7091_1g1_349 (ec41470_7091_1g1_914 p))) (ec41470_7091_1g1_725 p ec41470_7091_1g1_84 ec41470_7091_1g1_225 (nat_lit 7) (ec41470_7091_1g1_1024 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec41470_7091_1g1_72 ec41470_7091_1g1_463 (Nat.add ec41470_7091_1g1_201 ec41470_7091_1g1_153) ec41470_7091_1g1_342 ec41470_7091_1g1_133 (Nat.mul (nat_lit 10) ec41470_7091_1g1_176) (Nat.mul (nat_lit 7) ec41470_7091_1g1_124) (ec41470_7091_1g1_519 ec41470_7091_1g1_324 ec41470_7091_1g1_176 (nat_lit 10) (ec41470_7091_1g1_504 ec41470_7091_1g1_30 ec41470_7091_1g1_324 ec41470_7091_1g1_221 ec41470_7091_1g1_507)) (ec41470_7091_1g1_516 ec41470_7091_1g1_84 ec41470_7091_1g1_124 (nat_lit 7) (ec41470_7091_1g1_505 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_7091_1g1_771)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_7091_1g1_506 ec41470_7091_1g1_340 ec41470_7091_1g1_129 ec41470_7091_1g1_201 ec41470_7091_1g1_153 (ec41470_7091_1g1_516 ec41470_7091_1g1_324 ec41470_7091_1g1_157 (nat_lit 100) (ec41470_7091_1g1_505 ec41470_7091_1g1_30 ec41470_7091_1g1_324 ec41470_7091_1g1_221 ec41470_7091_1g1_507)) (ec41470_7091_1g1_519 ec41470_7091_1g1_84 ec41470_7091_1g1_109 (nat_lit 70) (ec41470_7091_1g1_504 (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_7091_1g1_771)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec41470_7091_1g1_1235 p)

private theorem ec41470_7091_1g1_1246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_698 ec41470_7091_1g1_863) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_698 ec41470_7091_1g1_863 Bool.false Bool.false (ec41470_7091_1g1_979 p ec41470_7091_1g1_692 Bool.false (nat_lit 57599) (ec41470_7091_1g1_973 p ec41470_7091_1g1_42 ec41470_7091_1g1_471 ec41470_7091_1g1_493 ec41470_7091_1g1_524 (ec41470_7091_1g1_969 p ec41470_7091_1g1_267 ec41470_7091_1g1_42 (ec41470_7091_1g1_843 p) (ec41470_7091_1g1_1104 p)) (ec41470_7091_1g1_965 p ec41470_7091_1g1_323 ec41470_7091_1g1_471 (ec41470_7091_1g1_907 p) (ec41470_7091_1g1_1046 p)) ec41470_7091_1g1_624)) (ec41470_7091_1g1_1223 p)

private theorem ec41470_7091_1g1_1247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_994 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_942 ec41470_7091_1g1_994) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_942 ec41470_7091_1g1_994 Bool.false Bool.false (ec41470_7091_1g1_1244 p r)

private theorem ec41470_7091_1g1_1248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_733 p) ec41470_7091_1g1_827 → @Eq Real (ec41470_7091_1g1_733 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_464 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_944 ec41470_7091_1g1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_464 p)) (ec41470_7091_1g1_733 p) ec41470_7091_1g1_944 ec41470_7091_1g1_827 (ec41470_7091_1g1_1240 p r)

private theorem ec41470_7091_1g1_1249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_939 ec41470_7091_1g1_936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_939 ec41470_7091_1g1_936 Bool.false Bool.false (ec41470_7091_1g1_1246 p)

private theorem ec41470_7091_1g1_1250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_329 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_632) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_632 (ec41470_7091_1g1_329 p) (ec41470_7091_1g1_1076 p r) (ec41470_7091_1g1_1237 p r)

private theorem ec41470_7091_1g1_1251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_632 (ec41470_7091_1g1_1076 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_632 (ec41470_7091_1g1_329 p) (ec41470_7091_1g1_1076 p r) (ec41470_7091_1g1_1237 p r)

private theorem ec41470_7091_1g1_1252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_329 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_632) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_632 (ec41470_7091_1g1_329 p) (ec41470_7091_1g1_1076 p r) (ec41470_7091_1g1_1237 p r)

private theorem ec41470_7091_1g1_1253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1g1_423 (ec41470_7091_1g1_352 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec41470_7091_1g1_158 (ec41470_7091_1g1_676 p) (Nat.add ec41470_7091_1g1_550 ec41470_7091_1g1_548) ec41470_7091_1g1_423 (ec41470_7091_1g1_352 p) (Nat.add ec41470_7091_1g1_247 ec41470_7091_1g1_295) (ec41470_7091_1g1_185 ec41470_7091_1g1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_7091_1g1_712 p) ec41470_7091_1g1_135 ec41470_7091_1g1_345 ec41470_7091_1g1_247 ec41470_7091_1g1_295 (ec41470_7091_1g1_711 p ec41470_7091_1g1_31 ec41470_7091_1g1_135 ec41470_7091_1g1_207 (ec41470_7091_1g1_998 p)) (ec41470_7091_1g1_725 p ec41470_7091_1g1_324 ec41470_7091_1g1_278 (nat_lit 64) (ec41470_7091_1g1_711 p ec41470_7091_1g1_64 ec41470_7091_1g1_324 ec41470_7091_1g1_349 (ec41470_7091_1g1_914 p)))) (ec41470_7091_1g1_714 p ec41470_7091_1g1_113 (ec41470_7091_1g1_352 p) ec41470_7091_1g1_547 (ec41470_7091_1g1_713 p)) (nat_lit 639) ((by decide +kernel)) (ec41470_7091_1g1_1245 p)

private theorem ec41470_7091_1g1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_350 p) ec41470_7091_1g1_735 → @Eq Real (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_828 ec41470_7091_1g1_735) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (ec41470_7091_1g1_163 p) (ec41470_7091_1g1_350 p) ec41470_7091_1g1_828 ec41470_7091_1g1_735 (ec41470_7091_1g1_1243 p r)

private theorem ec41470_7091_1g1_1255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1g1_330 p) ec41470_7091_1g1_127 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1g1_330 p) ec41470_7091_1g1_127) (ec41470_7091_1g1_352 p) ec41470_7091_1g1_423 (ec41470_7091_1g1_55 (nat_lit 64) (ec41470_7091_1g1_330 p) ec41470_7091_1g1_84 (ec41470_7091_1g1_1065 p)) (ec41470_7091_1g1_1253 p)

private theorem ec41470_7091_1g1_1256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_7091_1g1_127 (ec41470_7091_1g1_330 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_7091_1g1_330 p) ec41470_7091_1g1_127 (ec41470_7091_1g1_1255 p)

private theorem ec41470_7091_1g1_1257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1g1_329 p))) (Nat.mul (nat_lit 512) ec41470_7091_1g1_817) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_329 p) ec41470_7091_1g1_817 (nat_lit 512) (ec41470_7091_1g1_1250 p r)

private theorem ec41470_7091_1g1_1258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_137 ec41470_7091_1g1_683 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_329 p) ec41470_7091_1g1_137) (Nat.add ec41470_7091_1g1_818 ec41470_7091_1g1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1101 p r (ec41470_7091_1g1_329 p) ec41470_7091_1g1_137 ec41470_7091_1g1_818 ec41470_7091_1g1_683 (ec41470_7091_1g1_1252 p r)

private theorem ec41470_7091_1g1_1259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_705 ec41470_7091_1g1_854) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_705 ec41470_7091_1g1_854 Bool.false Bool.false (ec41470_7091_1g1_979 p ec41470_7091_1g1_695 Bool.false (nat_lit 57599) (ec41470_7091_1g1_973 p ec41470_7091_1g1_85 ec41470_7091_1g1_37 ec41470_7091_1g1_497 ec41470_7091_1g1_537 (ec41470_7091_1g1_982 p ec41470_7091_1g1_39 ec41470_7091_1g1_473 (nat_lit 10) (ec41470_7091_1g1_969 p ec41470_7091_1g1_261 ec41470_7091_1g1_39 (ec41470_7091_1g1_831 p) (ec41470_7091_1g1_1107 p))) (ec41470_7091_1g1_965 p ec41470_7091_1g1_335 ec41470_7091_1g1_37 (ec41470_7091_1g1_946 p) (ec41470_7091_1g1_966 p)) ec41470_7091_1g1_131)) (ec41470_7091_1g1_1241 p)

private theorem ec41470_7091_1g1_1260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_625 (ec41470_7091_1g1_1075 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_625 (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_1075 p r) (ec41470_7091_1g1_1251 p r)

private theorem ec41470_7091_1g1_1261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_625) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_625 (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_1075 p r) (ec41470_7091_1g1_1251 p r)

private theorem ec41470_7091_1g1_1262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_625) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_625 (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_1075 p r) (ec41470_7091_1g1_1251 p r)

private theorem ec41470_7091_1g1_1263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_529 p) ec41470_7091_1g1_761 → @Eq Real (ec41470_7091_1g1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1g1_329 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_822 ec41470_7091_1g1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1g1_329 p)) (ec41470_7091_1g1_529 p) ec41470_7091_1g1_822 ec41470_7091_1g1_761 (ec41470_7091_1g1_1257 p r)

private theorem ec41470_7091_1g1_1264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_630 ec41470_7091_1g1_820) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1179 p (ec41470_7091_1g1_1228 p)

private theorem ec41470_7091_1g1_1265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_661 ec41470_7091_1g1_734) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1167 p (ec41470_7091_1g1_1234 p)

private theorem ec41470_7091_1g1_1266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_623 ec41470_7091_1g1_819) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1193 p r (ec41470_7091_1g1_1231 p r)

private theorem ec41470_7091_1g1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_872 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_844 ec41470_7091_1g1_872) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_844 ec41470_7091_1g1_872 Bool.true Bool.false (ec41470_7091_1g1_1265 p)

private theorem ec41470_7091_1g1_1268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_74 p r) ec41470_7091_1g1_746 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_74 p r)) (Nat.add ec41470_7091_1g1_814 ec41470_7091_1g1_746) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1101 p r (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_74 p r) ec41470_7091_1g1_814 ec41470_7091_1g1_746 (ec41470_7091_1g1_1262 p r)

private theorem ec41470_7091_1g1_1269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_642 ec41470_7091_1g1_730) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1190 p r (ec41470_7091_1g1_1236 p r)

private theorem ec41470_7091_1g1_1270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_867 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_840 ec41470_7091_1g1_867) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_840 ec41470_7091_1g1_867 Bool.true Bool.false (ec41470_7091_1g1_1269 p r)

private theorem ec41470_7091_1g1_1271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_621) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_621 (ec41470_7091_1g1_355 p) (ec41470_7091_1g1_1074 p r) (ec41470_7091_1g1_1260 p r)

private theorem ec41470_7091_1g1_1272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_355 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_621) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_621 (ec41470_7091_1g1_355 p) (ec41470_7091_1g1_1074 p r) (ec41470_7091_1g1_1260 p r)

private theorem ec41470_7091_1g1_1273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_621 (ec41470_7091_1g1_1074 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_621 (ec41470_7091_1g1_355 p) (ec41470_7091_1g1_1074 p r) (ec41470_7091_1g1_1260 p r)

private theorem ec41470_7091_1g1_1274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_356 p) ec41470_7091_1g1_731 → @Eq Real (ec41470_7091_1g1_355 p) (ec41470_7091_1g1_356 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_811 ec41470_7091_1g1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_355 p) (ec41470_7091_1g1_356 p) ec41470_7091_1g1_811 ec41470_7091_1g1_731 (ec41470_7091_1g1_1272 p r)

private theorem ec41470_7091_1g1_1275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_617 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_613) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_613 (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_1070 p r) (ec41470_7091_1g1_1273 p r)

private theorem ec41470_7091_1g1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_617 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_613) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_613 (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_1070 p r) (ec41470_7091_1g1_1273 p r)

private theorem ec41470_7091_1g1_1277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_613 (ec41470_7091_1g1_1070 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_613 (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_1070 p r) (ec41470_7091_1g1_1273 p r)

private theorem ec41470_7091_1g1_1278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_123 p)) ec41470_7091_1g1_813 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_123 p))) (Nat.add ec41470_7091_1g1_807 ec41470_7091_1g1_813) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1096 p r (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_123 p) ec41470_7091_1g1_807 ec41470_7091_1g1_813 (ec41470_7091_1g1_1275 p r)

private theorem ec41470_7091_1g1_1279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_733 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_590 p) (ec41470_7091_1g1_464 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_944 ec41470_7091_1g1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1248 p r (ec41470_7091_1g1_1214 p r)

private theorem ec41470_7091_1g1_1280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_664 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_608 (ec41470_7091_1g1_664 p) (ec41470_7091_1g1_1067 p r) (ec41470_7091_1g1_1277 p r)

private theorem ec41470_7091_1g1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_608 (ec41470_7091_1g1_664 p) (ec41470_7091_1g1_1067 p r) (ec41470_7091_1g1_1277 p r)

private theorem ec41470_7091_1g1_1282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_608 (ec41470_7091_1g1_1067 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_608 (ec41470_7091_1g1_664 p) (ec41470_7091_1g1_1067 p r) (ec41470_7091_1g1_1277 p r)

private theorem ec41470_7091_1g1_1283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_118 p) ec41470_7091_1g1_770 → @Eq Real (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_664 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_806 ec41470_7091_1g1_770) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (ec41470_7091_1g1_664 p) (ec41470_7091_1g1_118 p) ec41470_7091_1g1_806 ec41470_7091_1g1_770 (ec41470_7091_1g1_1280 p r)

private theorem ec41470_7091_1g1_1284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_602 (ec41470_7091_1g1_1058 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_602 (ec41470_7091_1g1_567 p) (ec41470_7091_1g1_1058 p r) (ec41470_7091_1g1_1282 p r)

private theorem ec41470_7091_1g1_1285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_567 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_602 (ec41470_7091_1g1_567 p) (ec41470_7091_1g1_1058 p r) (ec41470_7091_1g1_1282 p r)

private theorem ec41470_7091_1g1_1286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_602 (ec41470_7091_1g1_567 p) (ec41470_7091_1g1_1058 p r) (ec41470_7091_1g1_1282 p r)

private theorem ec41470_7091_1g1_1287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_944 ec41470_7091_1g1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1279 p r ((ec41470_7091_1g1_709 p).2.2.2.2.2.2.1 (ec41470_7091_1g1_1134 p))

private theorem ec41470_7091_1g1_1288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_617 p) ec41470_7091_1g1_808 → @Eq Real (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_567 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_804 ec41470_7091_1g1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (ec41470_7091_1g1_567 p) (ec41470_7091_1g1_617 p) ec41470_7091_1g1_804 ec41470_7091_1g1_808 (ec41470_7091_1g1_1285 p r)

private theorem ec41470_7091_1g1_1289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_46 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_596 (ec41470_7091_1g1_46 p) (ec41470_7091_1g1_1056 p r) (ec41470_7091_1g1_1284 p r)

private theorem ec41470_7091_1g1_1290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_596 (ec41470_7091_1g1_1056 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_596 (ec41470_7091_1g1_46 p) (ec41470_7091_1g1_1056 p r) (ec41470_7091_1g1_1284 p r)

private theorem ec41470_7091_1g1_1291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_46 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_596 (ec41470_7091_1g1_46 p) (ec41470_7091_1g1_1056 p r) (ec41470_7091_1g1_1284 p r)

private theorem ec41470_7091_1g1_1292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_1009) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_1009 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1287 p r)

private theorem ec41470_7091_1g1_1293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_7091_1g1_46 p))) (Nat.mul (nat_lit 995) ec41470_7091_1g1_801) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_46 p) ec41470_7091_1g1_801 (nat_lit 995) (ec41470_7091_1g1_1289 p r)

private theorem ec41470_7091_1g1_1294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_331 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_592 (ec41470_7091_1g1_331 p) (ec41470_7091_1g1_1055 p r) (ec41470_7091_1g1_1290 p r)

private theorem ec41470_7091_1g1_1295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_331 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_592) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_592 (ec41470_7091_1g1_331 p) (ec41470_7091_1g1_1055 p r) (ec41470_7091_1g1_1290 p r)

private theorem ec41470_7091_1g1_1296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_592 (ec41470_7091_1g1_1055 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_592 (ec41470_7091_1g1_331 p) (ec41470_7091_1g1_1055 p r) (ec41470_7091_1g1_1290 p r)

private theorem ec41470_7091_1g1_1297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_939 ec41470_7091_1g1_936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1249 p (ec41470_7091_1g1_1259 p)

private theorem ec41470_7091_1g1_1298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1007 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1010 ec41470_7091_1g1_1007) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1010 ec41470_7091_1g1_1007 Bool.false Bool.true (ec41470_7091_1g1_1292 p r)

private theorem ec41470_7091_1g1_1299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_321 p) ec41470_7091_1g1_772 → @Eq Real (ec41470_7091_1g1_321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_7091_1g1_46 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_803 ec41470_7091_1g1_772) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_7091_1g1_46 p)) (ec41470_7091_1g1_321 p) ec41470_7091_1g1_803 ec41470_7091_1g1_772 (ec41470_7091_1g1_1293 p r)

private theorem ec41470_7091_1g1_1300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_137 ec41470_7091_1g1_683 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_331 p) ec41470_7091_1g1_137) (Nat.add ec41470_7091_1g1_797 ec41470_7091_1g1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1101 p r (ec41470_7091_1g1_331 p) ec41470_7091_1g1_137 ec41470_7091_1g1_797 ec41470_7091_1g1_683 (ec41470_7091_1g1_1295 p r)

private theorem ec41470_7091_1g1_1301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_360 p) ec41470_7091_1g1_794 → @Eq Real (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_331 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_796 ec41470_7091_1g1_794) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (ec41470_7091_1g1_331 p) (ec41470_7091_1g1_360 p) ec41470_7091_1g1_796 ec41470_7091_1g1_794 (ec41470_7091_1g1_1294 p r)

private theorem ec41470_7091_1g1_1302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_579 (ec41470_7091_1g1_1052 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_579 (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_1052 p r) (ec41470_7091_1g1_1296 p r)

private theorem ec41470_7091_1g1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_360 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_579) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_579 (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_1052 p r) (ec41470_7091_1g1_1296 p r)

private theorem ec41470_7091_1g1_1304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_360 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_579) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_579 (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_1052 p r) (ec41470_7091_1g1_1296 p r)

private theorem ec41470_7091_1g1_1305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_46 p) ec41470_7091_1g1_798 → @LE.le Real Real.instLE (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_46 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_793 ec41470_7091_1g1_798) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1093 p r (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_46 p) ec41470_7091_1g1_793 ec41470_7091_1g1_798 (ec41470_7091_1g1_1304 p r)

private theorem ec41470_7091_1g1_1306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_563) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_563 (ec41470_7091_1g1_330 p) (ec41470_7091_1g1_1050 p r) (ec41470_7091_1g1_1302 p r)

private theorem ec41470_7091_1g1_1307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_563 (ec41470_7091_1g1_1050 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_563 (ec41470_7091_1g1_330 p) (ec41470_7091_1g1_1050 p r) (ec41470_7091_1g1_1302 p r)

private theorem ec41470_7091_1g1_1308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_563) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_563 (ec41470_7091_1g1_330 p) (ec41470_7091_1g1_1050 p r) (ec41470_7091_1g1_1302 p r)

private theorem ec41470_7091_1g1_1309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_844 ec41470_7091_1g1_872) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1267 p (ec41470_7091_1g1_1264 p)

private theorem ec41470_7091_1g1_1310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_367 p) ec41470_7091_1g1_789 → @Eq Real (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_790 ec41470_7091_1g1_789) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (ec41470_7091_1g1_330 p) (ec41470_7091_1g1_367 p) ec41470_7091_1g1_790 ec41470_7091_1g1_789 (ec41470_7091_1g1_1308 p r)

private theorem ec41470_7091_1g1_1311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) ec41470_7091_1g1_1021 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_977 p ec41470_7091_1g1_995 ec41470_7091_1g1_1021 Bool.true Bool.false (ec41470_7091_1g1_1309 p)

private theorem ec41470_7091_1g1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_367 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_551 (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_1048 p r) (ec41470_7091_1g1_1307 p r)

private theorem ec41470_7091_1g1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_551 (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_1048 p r) (ec41470_7091_1g1_1307 p r)

private theorem ec41470_7091_1g1_1314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_551 (ec41470_7091_1g1_1048 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_551 (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_1048 p r) (ec41470_7091_1g1_1307 p r)

private theorem ec41470_7091_1g1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_840 ec41470_7091_1g1_867) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1270 p r (ec41470_7091_1g1_1266 p r)

private theorem ec41470_7091_1g1_1316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_103 p) ec41470_7091_1g1_718 → @LE.le Real Real.instLE (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_788 ec41470_7091_1g1_718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1093 p r (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_103 p) ec41470_7091_1g1_788 ec41470_7091_1g1_718 (ec41470_7091_1g1_1312 p r)

private theorem ec41470_7091_1g1_1317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) ec41470_7091_1g1_1030 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_972 p r) (Nat.add ec41470_7091_1g1_993 ec41470_7091_1g1_1030) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_985 p r ec41470_7091_1g1_993 ec41470_7091_1g1_1030 Bool.true Bool.false (ec41470_7091_1g1_1315 p r)

private theorem ec41470_7091_1g1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_542 (ec41470_7091_1g1_1045 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_542 (ec41470_7091_1g1_59 p) (ec41470_7091_1g1_1045 p r) (ec41470_7091_1g1_1314 p r)

private theorem ec41470_7091_1g1_1319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_542 (ec41470_7091_1g1_59 p) (ec41470_7091_1g1_1045 p r) (ec41470_7091_1g1_1314 p r)

private theorem ec41470_7091_1g1_1320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_542 (ec41470_7091_1g1_59 p) (ec41470_7091_1g1_1045 p r) (ec41470_7091_1g1_1314 p r)

private theorem ec41470_7091_1g1_1321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_59 p))) ec41470_7091_1g1_787 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1091 p r (ec41470_7091_1g1_59 p) ec41470_7091_1g1_787 (ec41470_7091_1g1_1320 p r)

private theorem ec41470_7091_1g1_1322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_120 p) ec41470_7091_1g1_823 → @Eq Real (ec41470_7091_1g1_59 p) (ec41470_7091_1g1_120 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_786 ec41470_7091_1g1_823) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_59 p) (ec41470_7091_1g1_120 p) ec41470_7091_1g1_786 ec41470_7091_1g1_823 (ec41470_7091_1g1_1319 p r)

private theorem ec41470_7091_1g1_1323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_123 p))) (Nat.add ec41470_7091_1g1_807 ec41470_7091_1g1_813) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1278 p r (ec41470_7091_1g1_1261 p r)

private theorem ec41470_7091_1g1_1324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_357 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_536) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_536 (ec41470_7091_1g1_357 p) (ec41470_7091_1g1_1043 p r) (ec41470_7091_1g1_1318 p r)

private theorem ec41470_7091_1g1_1325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_536) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_536 (ec41470_7091_1g1_357 p) (ec41470_7091_1g1_1043 p r) (ec41470_7091_1g1_1318 p r)

private theorem ec41470_7091_1g1_1326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_536 (ec41470_7091_1g1_1043 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_536 (ec41470_7091_1g1_357 p) (ec41470_7091_1g1_1043 p r) (ec41470_7091_1g1_1318 p r)

private theorem ec41470_7091_1g1_1327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_134 p) ec41470_7091_1g1_774 → @Eq Real (ec41470_7091_1g1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_59 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_787 ec41470_7091_1g1_774) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_59 p)) (ec41470_7091_1g1_134 p) ec41470_7091_1g1_787 ec41470_7091_1g1_774 (ec41470_7091_1g1_1321 p r)

private theorem ec41470_7091_1g1_1328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r))) (Nat.mul (nat_lit 256) ec41470_7091_1g1_766) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1g1_766) ec41470_7091_1g1_791)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1192 p r (ec41470_7091_1g1_1306 p r)

private theorem ec41470_7091_1g1_1329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_664 p) ec41470_7091_1g1_805 → @Eq Real (ec41470_7091_1g1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_123 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_937 ec41470_7091_1g1_805) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_123 p)) (ec41470_7091_1g1_664 p) ec41470_7091_1g1_937 ec41470_7091_1g1_805 (ec41470_7091_1g1_1323 p r)

private theorem ec41470_7091_1g1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_357 p))) ec41470_7091_1g1_784 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1091 p r (ec41470_7091_1g1_357 p) ec41470_7091_1g1_784 (ec41470_7091_1g1_1325 p r)

private theorem ec41470_7091_1g1_1331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1g1_120 p)) ec41470_7091_1g1_830 → @Eq Real (ec41470_7091_1g1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1g1_120 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_783 ec41470_7091_1g1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1g1_120 p)) ec41470_7091_1g1_783 ec41470_7091_1g1_830 (ec41470_7091_1g1_1324 p r)

private theorem ec41470_7091_1g1_1332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_523 (ec41470_7091_1g1_1041 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_523 ec41470_7091_1g1_45 (ec41470_7091_1g1_1041 p r) (ec41470_7091_1g1_1326 p r)

private theorem ec41470_7091_1g1_1333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_523) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_523 ec41470_7091_1g1_45 (ec41470_7091_1g1_1041 p r) (ec41470_7091_1g1_1326 p r)

private theorem ec41470_7091_1g1_1334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_523) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_523 ec41470_7091_1g1_45 (ec41470_7091_1g1_1041 p r) (ec41470_7091_1g1_1326 p r)

private theorem ec41470_7091_1g1_1335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_379 p) ec41470_7091_1g1_751 → @Eq Real (ec41470_7091_1g1_379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_357 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_784 ec41470_7091_1g1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_357 p)) (ec41470_7091_1g1_379 p) ec41470_7091_1g1_784 ec41470_7091_1g1_751 (ec41470_7091_1g1_1330 p r)

private theorem ec41470_7091_1g1_1336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1g1_36) ec41470_7091_1g1_760 → @Eq Real ec41470_7091_1g1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1g1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_782 ec41470_7091_1g1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r ec41470_7091_1g1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1g1_36) ec41470_7091_1g1_782 ec41470_7091_1g1_760 (ec41470_7091_1g1_1334 p r)

private theorem ec41470_7091_1g1_1337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_512 (ec41470_7091_1g1_1039 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_512 (ec41470_7091_1g1_139 p) (ec41470_7091_1g1_1039 p r) (ec41470_7091_1g1_1332 p r)

private theorem ec41470_7091_1g1_1338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_139 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_512 (ec41470_7091_1g1_139 p) (ec41470_7091_1g1_1039 p r) (ec41470_7091_1g1_1332 p r)

private theorem ec41470_7091_1g1_1339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_139 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_512 (ec41470_7091_1g1_139 p) (ec41470_7091_1g1_1039 p r) (ec41470_7091_1g1_1332 p r)

private theorem ec41470_7091_1g1_1340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_45 ec41470_7091_1g1_781 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_139 p) ec41470_7091_1g1_45) (Nat.add ec41470_7091_1g1_779 ec41470_7091_1g1_781) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1101 p r (ec41470_7091_1g1_139 p) ec41470_7091_1g1_45 ec41470_7091_1g1_779 ec41470_7091_1g1_781 (ec41470_7091_1g1_1339 p r)

private theorem ec41470_7091_1g1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_355 p) ec41470_7091_1g1_812 → @Eq Real (ec41470_7091_1g1_139 p) (ec41470_7091_1g1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_778 ec41470_7091_1g1_812) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_139 p) (ec41470_7091_1g1_355 p) ec41470_7091_1g1_778 ec41470_7091_1g1_812 (ec41470_7091_1g1_1338 p r)

private theorem ec41470_7091_1g1_1342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_134 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_500 (ec41470_7091_1g1_134 p) (ec41470_7091_1g1_1037 p r) (ec41470_7091_1g1_1337 p r)

private theorem ec41470_7091_1g1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_500 (ec41470_7091_1g1_134 p) (ec41470_7091_1g1_1037 p r) (ec41470_7091_1g1_1337 p r)

private theorem ec41470_7091_1g1_1344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_500 (ec41470_7091_1g1_1037 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_500 (ec41470_7091_1g1_134 p) (ec41470_7091_1g1_1037 p r) (ec41470_7091_1g1_1337 p r)

private theorem ec41470_7091_1g1_1345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_322 p) ec41470_7091_1g1_738 → @Eq Real (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_134 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_775 ec41470_7091_1g1_738) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (ec41470_7091_1g1_134 p) (ec41470_7091_1g1_322 p) ec41470_7091_1g1_775 ec41470_7091_1g1_738 (ec41470_7091_1g1_1342 p r)

private theorem ec41470_7091_1g1_1346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_489 (ec41470_7091_1g1_1034 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_489 (ec41470_7091_1g1_321 p) (ec41470_7091_1g1_1034 p r) (ec41470_7091_1g1_1344 p r)

private theorem ec41470_7091_1g1_1347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_489 (ec41470_7091_1g1_321 p) (ec41470_7091_1g1_1034 p r) (ec41470_7091_1g1_1344 p r)

private theorem ec41470_7091_1g1_1348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_321 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_489) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_489 (ec41470_7091_1g1_321 p) (ec41470_7091_1g1_1034 p r) (ec41470_7091_1g1_1344 p r)

private theorem ec41470_7091_1g1_1349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_567 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_804 ec41470_7091_1g1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1288 p r (ec41470_7091_1g1_1276 p r)

private theorem ec41470_7091_1g1_1350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_477) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_477 (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_1032 p r) (ec41470_7091_1g1_1346 p r)

private theorem ec41470_7091_1g1_1351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_477) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_477 (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_1032 p r) (ec41470_7091_1g1_1346 p r)

private theorem ec41470_7091_1g1_1352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_477 (ec41470_7091_1g1_1032 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_477 (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_1032 p r) (ec41470_7091_1g1_1346 p r)

private theorem ec41470_7091_1g1_1353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_804 ec41470_7091_1g1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1349 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1g1_610 p) (ec41470_7091_1g1_554 p) (ec41470_7091_1g1_1057 p))

private theorem ec41470_7091_1g1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_321 p)) ec41470_7091_1g1_773 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_321 p))) (Nat.add ec41470_7091_1g1_769 ec41470_7091_1g1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1096 p r (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_321 p) ec41470_7091_1g1_769 ec41470_7091_1g1_773 (ec41470_7091_1g1_1350 p r)

private theorem ec41470_7091_1g1_1355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_465 (ec41470_7091_1g1_1029 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_465 (ec41470_7091_1g1_8 p r) (ec41470_7091_1g1_1029 p r) (ec41470_7091_1g1_1352 p r)

private theorem ec41470_7091_1g1_1356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_8 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_465 (ec41470_7091_1g1_8 p r) (ec41470_7091_1g1_1029 p r) (ec41470_7091_1g1_1352 p r)

private theorem ec41470_7091_1g1_1357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_8 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_465) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_465 (ec41470_7091_1g1_8 p r) (ec41470_7091_1g1_1029 p r) (ec41470_7091_1g1_1352 p r)

private theorem ec41470_7091_1g1_1358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_932 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1353 p r)

private theorem ec41470_7091_1g1_1359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_59 p) (ec41470_7091_1g1_120 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_786 ec41470_7091_1g1_823) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1322 p r (ec41470_7091_1g1_1238 p r)

private theorem ec41470_7091_1g1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_786 ec41470_7091_1g1_823) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1359 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1g1_2 p) (ec41470_7091_1g1_65 p) (ec41470_7091_1g1_92 p))

private theorem ec41470_7091_1g1_1361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r))) (Nat.mul (nat_lit 256) ec41470_7091_1g1_766) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_766 (nat_lit 256) (ec41470_7091_1g1_1357 p r)

private theorem ec41470_7091_1g1_1362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_137 ec41470_7091_1g1_683 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_137) (Nat.add ec41470_7091_1g1_767 ec41470_7091_1g1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1101 p r (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_137 ec41470_7091_1g1_767 ec41470_7091_1g1_683 (ec41470_7091_1g1_1356 p r)

private theorem ec41470_7091_1g1_1363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_326 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_450 (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_1025 p r) (ec41470_7091_1g1_1355 p r)

private theorem ec41470_7091_1g1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_450 (ec41470_7091_1g1_1025 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_450 (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_1025 p r) (ec41470_7091_1g1_1355 p r)

private theorem ec41470_7091_1g1_1365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_326 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_450 (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_1025 p r) (ec41470_7091_1g1_1355 p r)

private theorem ec41470_7091_1g1_1366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_929) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_929 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1360 p r)

private theorem ec41470_7091_1g1_1367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_767 → @LE.le Real Real.instLE (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_8 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_765 ec41470_7091_1g1_767) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1093 p r (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_765 ec41470_7091_1g1_767 (ec41470_7091_1g1_1363 p r)

private theorem ec41470_7091_1g1_1368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_434 (ec41470_7091_1g1_529 p) (ec41470_7091_1g1_1018 p r) (ec41470_7091_1g1_1364 p r)

private theorem ec41470_7091_1g1_1369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_529 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_434 (ec41470_7091_1g1_529 p) (ec41470_7091_1g1_1018 p r) (ec41470_7091_1g1_1364 p r)

private theorem ec41470_7091_1g1_1370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_434 (ec41470_7091_1g1_1018 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_434 (ec41470_7091_1g1_529 p) (ec41470_7091_1g1_1018 p r) (ec41470_7091_1g1_1364 p r)

private theorem ec41470_7091_1g1_1371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_930 ec41470_7091_1g1_924) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_930 ec41470_7091_1g1_924 Bool.false Bool.false (ec41470_7091_1g1_1366 p r)

private theorem ec41470_7091_1g1_1372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_7091_1g1_120 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_783 ec41470_7091_1g1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1331 p r (ec41470_7091_1g1_1242 p r)

private theorem ec41470_7091_1g1_1373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_783 ec41470_7091_1g1_830) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1372 p r (ec41470_7091_1g1_283 p).2.1

private theorem ec41470_7091_1g1_1374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_529 p))) (Nat.mul (nat_lit 256) ec41470_7091_1g1_759) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_529 p) ec41470_7091_1g1_759 (nat_lit 256) (ec41470_7091_1g1_1369 p r)

private theorem ec41470_7091_1g1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_415 ec41470_7091_1g1_36 (ec41470_7091_1g1_1014 p r) (ec41470_7091_1g1_1370 p r)

private theorem ec41470_7091_1g1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_415 (ec41470_7091_1g1_1014 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_415 ec41470_7091_1g1_36 (ec41470_7091_1g1_1014 p r) (ec41470_7091_1g1_1370 p r)

private theorem ec41470_7091_1g1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_415 ec41470_7091_1g1_36 (ec41470_7091_1g1_1014 p r) (ec41470_7091_1g1_1370 p r)

private theorem ec41470_7091_1g1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_928) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_928 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1373 p r)

private theorem ec41470_7091_1g1_1379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_326 p) ec41470_7091_1g1_762 → @LT.lt Real Real.instLT (ec41470_7091_1g1_541 p) (ec41470_7091_1g1_326 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_763 ec41470_7091_1g1_762) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r (ec41470_7091_1g1_541 p) (ec41470_7091_1g1_326 p) ec41470_7091_1g1_763 ec41470_7091_1g1_762 (ec41470_7091_1g1_1374 p r)

private theorem ec41470_7091_1g1_1380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1g1_36) (Nat.mul (nat_lit 3) ec41470_7091_1g1_757) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1100 p r ec41470_7091_1g1_36 ec41470_7091_1g1_757 (nat_lit 3) (ec41470_7091_1g1_1377 p r)

private theorem ec41470_7091_1g1_1381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_324 ec41470_7091_1g1_697 → @Eq Real ec41470_7091_1g1_36 ec41470_7091_1g1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_758 ec41470_7091_1g1_697) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r ec41470_7091_1g1_36 ec41470_7091_1g1_324 ec41470_7091_1g1_758 ec41470_7091_1g1_697 (ec41470_7091_1g1_1375 p r)

private theorem ec41470_7091_1g1_1382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_27 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_399) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_399 (ec41470_7091_1g1_27 p r) (ec41470_7091_1g1_1011 p r) (ec41470_7091_1g1_1376 p r)

private theorem ec41470_7091_1g1_1383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_27 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_399) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_399 (ec41470_7091_1g1_27 p r) (ec41470_7091_1g1_1011 p r) (ec41470_7091_1g1_1376 p r)

private theorem ec41470_7091_1g1_1384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_399 (ec41470_7091_1g1_1011 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_399 (ec41470_7091_1g1_27 p r) (ec41470_7091_1g1_1011 p r) (ec41470_7091_1g1_1376 p r)

private theorem ec41470_7091_1g1_1385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_931 ec41470_7091_1g1_934) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_931 ec41470_7091_1g1_934 Bool.false Bool.false (ec41470_7091_1g1_1378 p r)

private theorem ec41470_7091_1g1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_529 p) ec41470_7091_1g1_761 → @Eq Real (ec41470_7091_1g1_27 p r) (ec41470_7091_1g1_529 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_753 ec41470_7091_1g1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_27 p r) (ec41470_7091_1g1_529 p) ec41470_7091_1g1_753 ec41470_7091_1g1_761 (ec41470_7091_1g1_1383 p r)

private theorem ec41470_7091_1g1_1387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_379 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_387 (ec41470_7091_1g1_379 p) (ec41470_7091_1g1_1001 p r) (ec41470_7091_1g1_1384 p r)

private theorem ec41470_7091_1g1_1388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_387 (ec41470_7091_1g1_1001 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_387 (ec41470_7091_1g1_379 p) (ec41470_7091_1g1_1001 p r) (ec41470_7091_1g1_1384 p r)

private theorem ec41470_7091_1g1_1389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_387 (ec41470_7091_1g1_379 p) (ec41470_7091_1g1_1001 p r) (ec41470_7091_1g1_1384 p r)

private theorem ec41470_7091_1g1_1390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_370 (ec41470_7091_1g1_996 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_370 (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_996 p r) (ec41470_7091_1g1_1388 p r)

private theorem ec41470_7091_1g1_1391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_370) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_370 (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_996 p r) (ec41470_7091_1g1_1388 p r)

private theorem ec41470_7091_1g1_1392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_74 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_370) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_370 (ec41470_7091_1g1_74 p r) (ec41470_7091_1g1_996 p r) (ec41470_7091_1g1_1388 p r)

private theorem ec41470_7091_1g1_1393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_46 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_793 ec41470_7091_1g1_798) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1305 p r (ec41470_7091_1g1_1291 p r)

private theorem ec41470_7091_1g1_1394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_793 ec41470_7091_1g1_798) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1393 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_7091_1g1_346 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_7091_1g1_33 p) (ec41470_7091_1g1_348 p))

private theorem ec41470_7091_1g1_1395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_74 p r))) (Nat.mul (nat_lit 65536) ec41470_7091_1g1_747) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_74 p r) ec41470_7091_1g1_747 (nat_lit 65536) (ec41470_7091_1g1_1391 p r)

private theorem ec41470_7091_1g1_1396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_334) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_334 (ec41470_7091_1g1_441 p) (ec41470_7091_1g1_953 p r) (ec41470_7091_1g1_1390 p r)

private theorem ec41470_7091_1g1_1397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_334 (ec41470_7091_1g1_953 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_334 (ec41470_7091_1g1_441 p) (ec41470_7091_1g1_953 p r) (ec41470_7091_1g1_1390 p r)

private theorem ec41470_7091_1g1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_334) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_334 (ec41470_7091_1g1_441 p) (ec41470_7091_1g1_953 p r) (ec41470_7091_1g1_1390 p r)

private theorem ec41470_7091_1g1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2680334470610943999)) ec41470_7091_1g1_925) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_925 Bool.false (nat_lit 2680334470610943999) (ec41470_7091_1g1_1394 p r)

private theorem ec41470_7091_1g1_1400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_137) ec41470_7091_1g1_856 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_749 ec41470_7091_1g1_856) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_137) ec41470_7091_1g1_749 ec41470_7091_1g1_856 (ec41470_7091_1g1_1395 p r)

private theorem ec41470_7091_1g1_1401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_360 p) (ec41470_7091_1g1_331 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_796 ec41470_7091_1g1_794) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1301 p r (ec41470_7091_1g1_1303 p r)

private theorem ec41470_7091_1g1_1402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_796 ec41470_7091_1g1_794) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1401 p r (ec41470_7091_1g1_344 p).2

private theorem ec41470_7091_1g1_1403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_441 p))) ec41470_7091_1g1_744 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1091 p r (ec41470_7091_1g1_441 p) ec41470_7091_1g1_744 (ec41470_7091_1g1_1396 p r)

private theorem ec41470_7091_1g1_1404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_320 (ec41470_7091_1g1_933 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_320 (ec41470_7091_1g1_430 p) (ec41470_7091_1g1_933 p r) (ec41470_7091_1g1_1397 p r)

private theorem ec41470_7091_1g1_1405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_430 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_320) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_320 (ec41470_7091_1g1_430 p) (ec41470_7091_1g1_933 p r) (ec41470_7091_1g1_1397 p r)

private theorem ec41470_7091_1g1_1406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_430 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_320) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_320 (ec41470_7091_1g1_430 p) (ec41470_7091_1g1_933 p r) (ec41470_7091_1g1_1397 p r)

private theorem ec41470_7091_1g1_1407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_139 p) ec41470_7091_1g1_45) ec41470_7091_1g1_900 → @Eq Real (ec41470_7091_1g1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_139 p) ec41470_7091_1g1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_743 ec41470_7091_1g1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_139 p) ec41470_7091_1g1_45) ec41470_7091_1g1_743 ec41470_7091_1g1_900 (ec41470_7091_1g1_1398 p r)

private theorem ec41470_7091_1g1_1408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_139 p) (ec41470_7091_1g1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_778 ec41470_7091_1g1_812) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1341 p r (ec41470_7091_1g1_1271 p r)

private theorem ec41470_7091_1g1_1409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_778 ec41470_7091_1g1_812) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1408 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1g1_93 p) (ec41470_7091_1g1_325 p) (ec41470_7091_1g1_409 p))

private theorem ec41470_7091_1g1_1410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_617 p) (ec41470_7091_1g1_123 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_937 ec41470_7091_1g1_805) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1329 p r (ec41470_7091_1g1_1281 p r)

private theorem ec41470_7091_1g1_1411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2680334470610943999)) ec41470_7091_1g1_923) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_923 Bool.false (nat_lit 2680334470610943999) (ec41470_7091_1g1_1402 p r)

private theorem ec41470_7091_1g1_1412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_464 p) ec41470_7091_1g1_835 → @Eq Real (ec41470_7091_1g1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_441 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_744 ec41470_7091_1g1_835) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_441 p)) (ec41470_7091_1g1_464 p) ec41470_7091_1g1_744 ec41470_7091_1g1_835 (ec41470_7091_1g1_1403 p r)

private theorem ec41470_7091_1g1_1413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_322 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_302 (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_898 p r) (ec41470_7091_1g1_1404 p r)

private theorem ec41470_7091_1g1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_302 (ec41470_7091_1g1_898 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_302 (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_898 p r) (ec41470_7091_1g1_1404 p r)

private theorem ec41470_7091_1g1_1415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_302) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_302 (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_898 p r) (ec41470_7091_1g1_1404 p r)

private theorem ec41470_7091_1g1_1416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_922) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_922 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1409 p r)

private theorem ec41470_7091_1g1_1417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_968 p) (Nat.add ec41470_7091_1g1_995 ec41470_7091_1g1_1021) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1311 p (ec41470_7091_1g1_1297 p)

private theorem ec41470_7091_1g1_1418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_937 ec41470_7091_1g1_805) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1410 p r ((ec41470_7091_1g1_635 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_7091_1g1_1110 p))

private theorem ec41470_7091_1g1_1419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_292 (ec41470_7091_1g1_861 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_292 (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_861 p r) (ec41470_7091_1g1_1414 p r)

private theorem ec41470_7091_1g1_1420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_350 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_292) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_292 (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_861 p r) (ec41470_7091_1g1_1414 p r)

private theorem ec41470_7091_1g1_1421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_292) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_292 (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_861 p r) (ec41470_7091_1g1_1414 p r)

private theorem ec41470_7091_1g1_1422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_430 p)) ec41470_7091_1g1_742 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_430 p))) (Nat.add ec41470_7091_1g1_739 ec41470_7091_1g1_742) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1096 p r (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_430 p) ec41470_7091_1g1_739 ec41470_7091_1g1_742 (ec41470_7091_1g1_1413 p r)

private theorem ec41470_7091_1g1_1423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_897 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_926 ec41470_7091_1g1_897) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_926 ec41470_7091_1g1_897 Bool.false Bool.false (ec41470_7091_1g1_1411 p r)

private theorem ec41470_7091_1g1_1424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_350 p))) (Nat.mul (nat_lit 65536) ec41470_7091_1g1_736) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_350 p) ec41470_7091_1g1_736 (nat_lit 65536) (ec41470_7091_1g1_1421 p r)

private theorem ec41470_7091_1g1_1425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_356 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_274 (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_839 p r) (ec41470_7091_1g1_1419 p r)

private theorem ec41470_7091_1g1_1426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_274) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_274 (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_839 p r) (ec41470_7091_1g1_1419 p r)

private theorem ec41470_7091_1g1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_274 (ec41470_7091_1g1_839 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_274 (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_839 p r) (ec41470_7091_1g1_1419 p r)

private theorem ec41470_7091_1g1_1428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_1002) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_1002 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1418 p r)

private theorem ec41470_7091_1g1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_441 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_744 ec41470_7091_1g1_835) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1412 p r (ec41470_7091_1g1_1086 p r ec41470_7091_1g1_666 (ec41470_7091_1g1_464 p) (ec41470_7091_1g1_1084 p r) (ec41470_7091_1g1_1087 p r))

private theorem ec41470_7091_1g1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_744 ec41470_7091_1g1_835) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1429 p r (ec41470_7091_1g1_439 p).1

private theorem ec41470_7091_1g1_1431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_234 (ec41470_7091_1g1_103 p) (ec41470_7091_1g1_809 p r) (ec41470_7091_1g1_1427 p r)

private theorem ec41470_7091_1g1_1432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_234 (ec41470_7091_1g1_809 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_234 (ec41470_7091_1g1_103 p) (ec41470_7091_1g1_809 p r) (ec41470_7091_1g1_1427 p r)

private theorem ec41470_7091_1g1_1433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_103 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_234 (ec41470_7091_1g1_103 p) (ec41470_7091_1g1_809 p r) (ec41470_7091_1g1_1427 p r)

private theorem ec41470_7091_1g1_1434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_379 p)) ec41470_7091_1g1_752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_379 p))) (Nat.add ec41470_7091_1g1_729 ec41470_7091_1g1_752) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1096 p r (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_379 p) ec41470_7091_1g1_729 ec41470_7091_1g1_752 (ec41470_7091_1g1_1425 p r)

private theorem ec41470_7091_1g1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_329 p) ec41470_7091_1g1_137) ec41470_7091_1g1_883 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_329 p) ec41470_7091_1g1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_737 ec41470_7091_1g1_883) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_329 p) ec41470_7091_1g1_137) ec41470_7091_1g1_737 ec41470_7091_1g1_883 (ec41470_7091_1g1_1424 p r)

private theorem ec41470_7091_1g1_1436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_911) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_911 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1430 p r)

private theorem ec41470_7091_1g1_1437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1g1_103 p))) (Nat.mul (nat_lit 10000) ec41470_7091_1g1_720) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_103 p) ec41470_7091_1g1_720 (nat_lit 10000) (ec41470_7091_1g1_1433 p r)

private theorem ec41470_7091_1g1_1438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_219 (ec41470_7091_1g1_756 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_219 (ec41470_7091_1g1_354 p) (ec41470_7091_1g1_756 p r) (ec41470_7091_1g1_1432 p r)

private theorem ec41470_7091_1g1_1439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_219 (ec41470_7091_1g1_354 p) (ec41470_7091_1g1_756 p r) (ec41470_7091_1g1_1432 p r)

private theorem ec41470_7091_1g1_1440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_354 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_219 (ec41470_7091_1g1_354 p) (ec41470_7091_1g1_756 p r) (ec41470_7091_1g1_1432 p r)

private theorem ec41470_7091_1g1_1441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec41470_7091_1g1_329 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_822 ec41470_7091_1g1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1263 p r (ec41470_7091_1g1_1368 p r)

private theorem ec41470_7091_1g1_1442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_822 ec41470_7091_1g1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1441 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_7091_1g1_529 p) (ec41470_7091_1g1_329 p) Bool.false (nat_lit 512) (nat_lit 0) (ec41470_7091_1g1_526 p))

private theorem ec41470_7091_1g1_1443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_790 ec41470_7091_1g1_789) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1310 p r (ec41470_7091_1g1_1313 p r)

private theorem ec41470_7091_1g1_1444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_790 ec41470_7091_1g1_789) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1443 p r (ec41470_7091_1g1_337 p).2

private theorem ec41470_7091_1g1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_917 ec41470_7091_1g1_857) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_917 ec41470_7091_1g1_857 Bool.false Bool.false (ec41470_7091_1g1_1436 p r)

private theorem ec41470_7091_1g1_1446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_90 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_151 (ec41470_7091_1g1_90 p r) (ec41470_7091_1g1_727 p r) (ec41470_7091_1g1_1438 p r)

private theorem ec41470_7091_1g1_1447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_90 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_151 (ec41470_7091_1g1_90 p r) (ec41470_7091_1g1_727 p r) (ec41470_7091_1g1_1438 p r)

private theorem ec41470_7091_1g1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_151 (ec41470_7091_1g1_727 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_151 (ec41470_7091_1g1_90 p r) (ec41470_7091_1g1_727 p r) (ec41470_7091_1g1_1438 p r)

private theorem ec41470_7091_1g1_1449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_354 p))) (Nat.mul (nat_lit 65536) ec41470_7091_1g1_706) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r (ec41470_7091_1g1_354 p) ec41470_7091_1g1_706 (nat_lit 65536) (ec41470_7091_1g1_1440 p r)

private theorem ec41470_7091_1g1_1450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_354 p) ec41470_7091_1g1_708 → @Eq Real (ec41470_7091_1g1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1g1_103 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_732 ec41470_7091_1g1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1g1_103 p)) (ec41470_7091_1g1_354 p) ec41470_7091_1g1_732 ec41470_7091_1g1_708 (ec41470_7091_1g1_1437 p r)

private theorem ec41470_7091_1g1_1451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 1638399)) ec41470_7091_1g1_919) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_919 Bool.false (nat_lit 1638399) (ec41470_7091_1g1_1442 p r)

private theorem ec41470_7091_1g1_1452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 1756583998659588259839999999)) ec41470_7091_1g1_918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_918 Bool.false (nat_lit 1756583998659588259839999999) (ec41470_7091_1g1_1444 p r)

private theorem ec41470_7091_1g1_1453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_324) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_117 ec41470_7091_1g1_324 (ec41470_7091_1g1_616 p r) (ec41470_7091_1g1_1448 p r)

private theorem ec41470_7091_1g1_1454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_117 ec41470_7091_1g1_324 (ec41470_7091_1g1_616 p r) (ec41470_7091_1g1_1448 p r)

private theorem ec41470_7091_1g1_1455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_117 (ec41470_7091_1g1_616 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_117 ec41470_7091_1g1_324 (ec41470_7091_1g1_616 p r) (ec41470_7091_1g1_1448 p r)

private theorem ec41470_7091_1g1_1456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_27 p r) ec41470_7091_1g1_754 → @Eq Real (ec41470_7091_1g1_90 p r) (ec41470_7091_1g1_27 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_700 ec41470_7091_1g1_754) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_90 p r) (ec41470_7091_1g1_27 p r) ec41470_7091_1g1_700 ec41470_7091_1g1_754 (ec41470_7091_1g1_1447 p r)

private theorem ec41470_7091_1g1_1457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_331 p) ec41470_7091_1g1_137) ec41470_7091_1g1_870 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_354 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_331 p) ec41470_7091_1g1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_723 ec41470_7091_1g1_870) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_354 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_331 p) ec41470_7091_1g1_137) ec41470_7091_1g1_723 ec41470_7091_1g1_870 (ec41470_7091_1g1_1449 p r)

private theorem ec41470_7091_1g1_1458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_664 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_806 ec41470_7091_1g1_770) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1283 p r (ec41470_7091_1g1_1351 p r)

private theorem ec41470_7091_1g1_1459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_806 ec41470_7091_1g1_770) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1458 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1g1_73 p) (ec41470_7091_1g1_658 p) (ec41470_7091_1g1_80 p))

private theorem ec41470_7091_1g1_1460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1006 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_920 ec41470_7091_1g1_1006) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_920 ec41470_7091_1g1_1006 Bool.false Bool.false (ec41470_7091_1g1_1451 p r)

private theorem ec41470_7091_1g1_1461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_63 (ec41470_7091_1g1_508 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_63 (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_508 p r) (ec41470_7091_1g1_1455 p r)

private theorem ec41470_7091_1g1_1462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_298 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_63 (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_508 p r) (ec41470_7091_1g1_1455 p r)

private theorem ec41470_7091_1g1_1463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_298 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_63 (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_508 p r) (ec41470_7091_1g1_1455 p r)

private theorem ec41470_7091_1g1_1464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_7091_1g1_324)) (Nat.mul (nat_lit 100) ec41470_7091_1g1_696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r ec41470_7091_1g1_324 ec41470_7091_1g1_696 (nat_lit 100) (ec41470_7091_1g1_1453 p r)

private theorem ec41470_7091_1g1_1465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_912) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_912 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1459 p r)

private theorem ec41470_7091_1g1_1466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (ec41470_7091_1g1_393 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 ec41470_7091_1g1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r ec41470_7091_1g1_25 (ec41470_7091_1g1_393 p r) ec41470_7091_1g1_194 (ec41470_7091_1g1_1461 p r)

private theorem ec41470_7091_1g1_1467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_393 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 ec41470_7091_1g1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r ec41470_7091_1g1_25 (ec41470_7091_1g1_393 p r) ec41470_7091_1g1_194 (ec41470_7091_1g1_1461 p r)

private theorem ec41470_7091_1g1_1468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r) ec41470_7091_1g1_25 ec41470_7091_1g1_194 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1088 p r ec41470_7091_1g1_25 (ec41470_7091_1g1_393 p r) ec41470_7091_1g1_194 (ec41470_7091_1g1_1461 p r)

private theorem ec41470_7091_1g1_1469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_90 p r) ec41470_7091_1g1_701 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_90 p r)) (Nat.add ec41470_7091_1g1_687 ec41470_7091_1g1_701) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1101 p r (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_90 p r) ec41470_7091_1g1_687 ec41470_7091_1g1_701 (ec41470_7091_1g1_1462 p r)

private theorem ec41470_7091_1g1_1470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_129 ec41470_7091_1g1_680 → @LT.lt Real Real.instLT ec41470_7091_1g1_340 ec41470_7091_1g1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_699 ec41470_7091_1g1_680) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r ec41470_7091_1g1_340 ec41470_7091_1g1_129 ec41470_7091_1g1_699 ec41470_7091_1g1_680 (ec41470_7091_1g1_1464 p r)

private theorem ec41470_7091_1g1_1471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_74 p r)) ec41470_7091_1g1_904 → @Eq Real (ec41470_7091_1g1_298 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_74 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_688 ec41470_7091_1g1_904) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_298 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_74 p r)) ec41470_7091_1g1_688 ec41470_7091_1g1_904 (ec41470_7091_1g1_1463 p r)

private theorem ec41470_7091_1g1_1472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_7091_1g1_636 p) (ec41470_7091_1g1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_7091_1g1_1227 p (ec41470_7091_1g1_1417 p)

private theorem ec41470_7091_1g1_1473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_541 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_541 p)) (ec41470_7091_1g1_351 p) (ec41470_7091_1g1_636 p) (ec41470_7091_1g1_88 (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_529 p) (ec41470_7091_1g1_1064 p)) (ec41470_7091_1g1_1472 p)

private theorem ec41470_7091_1g1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_7091_1g1_541 p) (ec41470_7091_1g1_326 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_541 p) (ec41470_7091_1g1_1473 p)

private theorem ec41470_7091_1g1_1475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_321 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_7091_1g1_46 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_803 ec41470_7091_1g1_772) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1299 p r (ec41470_7091_1g1_1347 p r)

private theorem ec41470_7091_1g1_1476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_803 ec41470_7091_1g1_772) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1475 p r (ec41470_7091_1g1_231 p).2.1

private theorem ec41470_7091_1g1_1477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_7091_1g1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_7091_1g1_670 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1089 p r (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 129613021868987143743129365971923701374287923200)) (ec41470_7091_1g1_1468 p r)

private theorem ec41470_7091_1g1_1478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_7091_1g1_670 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1086 p r (nat_lit 1) ec41470_7091_1g1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 129613021868987143743129365971923701374287923200)) (ec41470_7091_1g1_1468 p r)

private theorem ec41470_7091_1g1_1479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_90 p r)) ec41470_7091_1g1_845 → @Eq Real (ec41470_7091_1g1_393 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_90 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_682 ec41470_7091_1g1_845) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1099 p r (ec41470_7091_1g1_393 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_90 p r)) ec41470_7091_1g1_682 ec41470_7091_1g1_845 (ec41470_7091_1g1_1467 p r)

private theorem ec41470_7091_1g1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_74 p r)) (Nat.add ec41470_7091_1g1_814 ec41470_7091_1g1_746) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1268 p r (ec41470_7091_1g1_1392 p r)

private theorem ec41470_7091_1g1_1481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_7091_1g1_84) (Nat.mul (nat_lit 70) ec41470_7091_1g1_675) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1102 p r (nat_lit 70) (ec41470_7091_1g1_1478 p r)

private theorem ec41470_7091_1g1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_7091_1g1_84) (Nat.mul (nat_lit 1048576) ec41470_7091_1g1_675) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1102 p r (nat_lit 1048576) (ec41470_7091_1g1_1478 p r)

private theorem ec41470_7091_1g1_1483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_7091_1g1_84)) (Nat.mul (nat_lit 18446744073709551616) ec41470_7091_1g1_677) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1098 p r ec41470_7091_1g1_84 ec41470_7091_1g1_677 (nat_lit 18446744073709551616) (ec41470_7091_1g1_1477 p r)

private theorem ec41470_7091_1g1_1484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_910) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_910 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1476 p r)

private theorem ec41470_7091_1g1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add (nat_lit 0) ec41470_7091_1g1_675) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_7091_1g1_84 (nat_lit 0) ec41470_7091_1g1_675 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_7091_1g1_1090 p r)) (ec41470_7091_1g1_1478 p r)

private theorem ec41470_7091_1g1_1486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add (nat_lit 0) ec41470_7091_1g1_675) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1485 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_7091_1g1_1487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_330 p) ec41470_7091_1g1_791 → @LT.lt Real Real.instLT ec41470_7091_1g1_127 (ec41470_7091_1g1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_681 ec41470_7091_1g1_791) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1097 p r ec41470_7091_1g1_127 (ec41470_7091_1g1_330 p) ec41470_7091_1g1_681 ec41470_7091_1g1_791 (ec41470_7091_1g1_1483 p r)

private theorem ec41470_7091_1g1_1488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_350 p) (ec41470_7091_1g1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_828 ec41470_7091_1g1_735) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1254 p r (ec41470_7091_1g1_1420 p r)

private theorem ec41470_7091_1g1_1489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_828 ec41470_7091_1g1_735) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1488 p r (ec41470_7091_1g1_287 p)

private theorem ec41470_7091_1g1_1490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 32403255467246785930509603296016745411305799679)) ec41470_7091_1g1_685) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_685 Bool.true (nat_lit 32403255467246785930509603296016745411305799679) (ec41470_7091_1g1_1486 p r)

private theorem ec41470_7091_1g1_1491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 54975581388799)) ec41470_7091_1g1_903) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_903 Bool.false (nat_lit 54975581388799) (ec41470_7091_1g1_1489 p r)

private theorem ec41470_7091_1g1_1492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_59 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_787 ec41470_7091_1g1_774) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1327 p r (ec41470_7091_1g1_1343 p r)

private theorem ec41470_7091_1g1_1493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_787 ec41470_7091_1g1_774) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1492 p r (ec41470_7091_1g1_53 p).1

private theorem ec41470_7091_1g1_1494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_139 p) ec41470_7091_1g1_45) (Nat.add ec41470_7091_1g1_779 ec41470_7091_1g1_781) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1340 p r (ec41470_7091_1g1_1333 p r)

private theorem ec41470_7091_1g1_1495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_7091_1g1_733 p) (ec41470_7091_1g1_393 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_829 ec41470_7091_1g1_684) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1229 p r (ec41470_7091_1g1_1466 p r)

private theorem ec41470_7091_1g1_1496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_902) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_902 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1493 p r)

private theorem ec41470_7091_1g1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_355 p) (ec41470_7091_1g1_356 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_811 ec41470_7091_1g1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1274 p r (ec41470_7091_1g1_1426 p r)

private theorem ec41470_7091_1g1_1498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_811 ec41470_7091_1g1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1497 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1g1_325 p) (ec41470_7091_1g1_327 p) (ec41470_7091_1g1_138 p))

private theorem ec41470_7091_1g1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_906 ec41470_7091_1g1_916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_906 ec41470_7091_1g1_916 Bool.false Bool.false (ec41470_7091_1g1_1496 p r)

private theorem ec41470_7091_1g1_1500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_896 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1498 p r)

private theorem ec41470_7091_1g1_1501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1g1_766) ec41470_7091_1g1_791)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1328 p r (ec41470_7091_1g1_1361 p r)

private theorem ec41470_7091_1g1_1502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (Nat.add ec41470_7091_1g1_1147 (Nat.mul (Nat.succ (nat_lit 41264742424)) (Nat.add (Nat.mul (nat_lit 256) ec41470_7091_1g1_766) ec41470_7091_1g1_791)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1501 p r (nat_lit 41264742424)

private theorem ec41470_7091_1g1_1503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 s → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1502 p r ((by decide +kernel))

private theorem ec41470_7091_1g1_1504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129613021868987143743129365971923701374287923200) ec41470_7091_1g1_670 (ec41470_7091_1g1_1085 p r)) ec41470_7091_1g1_1147 Bool.true → @LE.le Real Real.instLE (ec41470_7091_1g1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec41470_7091_1g1_8 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1503 p r Bool.true

private theorem ec41470_7091_1g1_1505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_329 p) ec41470_7091_1g1_137) (Nat.add ec41470_7091_1g1_818 ec41470_7091_1g1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1258 p r (ec41470_7091_1g1_1482 p r)

private theorem ec41470_7091_1g1_1506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_321 p))) (Nat.add ec41470_7091_1g1_769 ec41470_7091_1g1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1354 p r (ec41470_7091_1g1_1348 p r)

private theorem ec41470_7091_1g1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_430 p) ec41470_7091_1g1_741 → @Eq Real (ec41470_7091_1g1_430 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_321 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_890 ec41470_7091_1g1_741) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_321 p)) (ec41470_7091_1g1_430 p) ec41470_7091_1g1_890 ec41470_7091_1g1_741 (ec41470_7091_1g1_1506 p r)

private theorem ec41470_7091_1g1_1508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7091_1g1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_7091_1g1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_782 ec41470_7091_1g1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1336 p r (ec41470_7091_1g1_1380 p r)

private theorem ec41470_7091_1g1_1509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_782 ec41470_7091_1g1_760) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1508 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel)))

private theorem ec41470_7091_1g1_1510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_379 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_7091_1g1_357 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_784 ec41470_7091_1g1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1335 p r (ec41470_7091_1g1_1389 p r)

private theorem ec41470_7091_1g1_1511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_784 ec41470_7091_1g1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1510 p r (ec41470_7091_1g1_353 p).1

private theorem ec41470_7091_1g1_1512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_891) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_891 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1509 p r)

private theorem ec41470_7091_1g1_1513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_885) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_885 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1511 p r)

private theorem ec41470_7091_1g1_1514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1020 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_895 ec41470_7091_1g1_1020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_895 ec41470_7091_1g1_1020 Bool.false Bool.false (ec41470_7091_1g1_1512 p r)

private theorem ec41470_7091_1g1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_8 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_765 ec41470_7091_1g1_767) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1367 p r (ec41470_7091_1g1_1356 p r)

private theorem ec41470_7091_1g1_1516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_765 ec41470_7091_1g1_767) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1515 p r (ec41470_7091_1g1_38 p r)

private theorem ec41470_7091_1g1_1517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_888 ec41470_7091_1g1_858) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_888 ec41470_7091_1g1_858 Bool.false Bool.false (ec41470_7091_1g1_1513 p r)

private theorem ec41470_7091_1g1_1518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 10522669881599)) ec41470_7091_1g1_880) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_880 Bool.false (nat_lit 10522669881599) (ec41470_7091_1g1_1516 p r)

private theorem ec41470_7091_1g1_1519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_7091_1g1_367 p) (ec41470_7091_1g1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_788 ec41470_7091_1g1_718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1316 p r (ec41470_7091_1g1_1431 p r)

private theorem ec41470_7091_1g1_1520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_788 ec41470_7091_1g1_718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1519 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_7091_1g1_343 p) (ec41470_7091_1g1_62 p) (ec41470_7091_1g1_32 p) (ec41470_7091_1g1_347 p))

private theorem ec41470_7091_1g1_1521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_921 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_882 ec41470_7091_1g1_921) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_882 ec41470_7091_1g1_921 Bool.false Bool.false (ec41470_7091_1g1_1518 p r)

private theorem ec41470_7091_1g1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 1756583998659588259839999999)) ec41470_7091_1g1_875) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_875 Bool.false (nat_lit 1756583998659588259839999999) (ec41470_7091_1g1_1520 p r)

private theorem ec41470_7091_1g1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_931 ec41470_7091_1g1_934) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1385 p r (ec41470_7091_1g1_1358 p r)

private theorem ec41470_7091_1g1_1524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_7091_1g1_541 p) (ec41470_7091_1g1_326 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_763 ec41470_7091_1g1_762) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1379 p r (ec41470_7091_1g1_1365 p r)

private theorem ec41470_7091_1g1_1525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_927 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_877 ec41470_7091_1g1_927) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_877 ec41470_7091_1g1_927 Bool.false Bool.false (ec41470_7091_1g1_1522 p r)

private theorem ec41470_7091_1g1_1526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_331 p) ec41470_7091_1g1_137) (Nat.add ec41470_7091_1g1_797 ec41470_7091_1g1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1300 p r (ec41470_7091_1g1_1482 p r)

private theorem ec41470_7091_1g1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_134 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_775 ec41470_7091_1g1_738) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1345 p r (ec41470_7091_1g1_1415 p r)

private theorem ec41470_7091_1g1_1528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_775 ec41470_7091_1g1_738) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1527 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_7091_1g1_310 p) (ec41470_7091_1g1_96 p) (ec41470_7091_1g1_520 p))

private theorem ec41470_7091_1g1_1529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_27 p r) (ec41470_7091_1g1_529 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_753 ec41470_7091_1g1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1386 p r (ec41470_7091_1g1_1368 p r)

private theorem ec41470_7091_1g1_1530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_753 ec41470_7091_1g1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1529 p r (ec41470_7091_1g1_4 p r).1

private theorem ec41470_7091_1g1_1531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_869) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_869 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1528 p r)

private theorem ec41470_7091_1g1_1532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_871) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_871 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1530 p r)

private theorem ec41470_7091_1g1_1533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7091_1g1_127 (ec41470_7091_1g1_330 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_681 ec41470_7091_1g1_791) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1487 p r (ec41470_7091_1g1_1306 p r)

private theorem ec41470_7091_1g1_1534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_874 ec41470_7091_1g1_1003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_874 ec41470_7091_1g1_1003 Bool.false Bool.false (ec41470_7091_1g1_1531 p r)

private theorem ec41470_7091_1g1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1012 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_873 ec41470_7091_1g1_1012) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_873 ec41470_7091_1g1_1012 Bool.false Bool.false (ec41470_7091_1g1_1532 p r)

private theorem ec41470_7091_1g1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_930 ec41470_7091_1g1_924) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1371 p r (ec41470_7091_1g1_1416 p r)

private theorem ec41470_7091_1g1_1537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1033 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1019 ec41470_7091_1g1_1033) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1019 ec41470_7091_1g1_1033 Bool.false Bool.false (ec41470_7091_1g1_1536 p r)

private theorem ec41470_7091_1g1_1538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_379 p))) (Nat.add ec41470_7091_1g1_729 ec41470_7091_1g1_752) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1434 p r (ec41470_7091_1g1_1387 p r)

private theorem ec41470_7091_1g1_1539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_567 p) ec41470_7091_1g1_802 → @Eq Real (ec41470_7091_1g1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_379 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_860 ec41470_7091_1g1_802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_379 p)) (ec41470_7091_1g1_567 p) ec41470_7091_1g1_860 ec41470_7091_1g1_802 (ec41470_7091_1g1_1538 p r)

private theorem ec41470_7091_1g1_1540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_681 ec41470_7091_1g1_791) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1533 p r (ec41470_7091_1g1_1256 p)

private theorem ec41470_7091_1g1_1541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_430 p))) (Nat.add ec41470_7091_1g1_739 ec41470_7091_1g1_742) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1422 p r (ec41470_7091_1g1_1406 p r)

private theorem ec41470_7091_1g1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_7091_1g1_36 ec41470_7091_1g1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_758 ec41470_7091_1g1_697) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1381 p r (ec41470_7091_1g1_1454 p r)

private theorem ec41470_7091_1g1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_758 ec41470_7091_1g1_697) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1542 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_7091_1g1_1544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_90 p r) (ec41470_7091_1g1_27 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_700 ec41470_7091_1g1_754) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1456 p r (ec41470_7091_1g1_1382 p r)

private theorem ec41470_7091_1g1_1545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_700 ec41470_7091_1g1_754) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1544 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_7091_1g1_27 p r)).2

private theorem ec41470_7091_1g1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_137) (Nat.add ec41470_7091_1g1_767 ec41470_7091_1g1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1362 p r (ec41470_7091_1g1_1482 p r)

private theorem ec41470_7091_1g1_1547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 1756583998659588218575257574)) ec41470_7091_1g1_866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_866 Bool.true (nat_lit 1756583998659588218575257574) (ec41470_7091_1g1_1540 p r)

private theorem ec41470_7091_1g1_1548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (ec41470_7091_1g1_590 p) ec41470_7091_1g1_832 → @Eq Real (ec41470_7091_1g1_590 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_430 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_855 ec41470_7091_1g1_832) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1094 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_430 p)) (ec41470_7091_1g1_590 p) ec41470_7091_1g1_855 ec41470_7091_1g1_832 (ec41470_7091_1g1_1541 p r)

private theorem ec41470_7091_1g1_1549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 8081410464153599)) ec41470_7091_1g1_852) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_852 Bool.false (nat_lit 8081410464153599) (ec41470_7091_1g1_1543 p r)

private theorem ec41470_7091_1g1_1550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_853) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_853 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1545 p r)

private theorem ec41470_7091_1g1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_881 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_868 ec41470_7091_1g1_881) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_868 ec41470_7091_1g1_881 Bool.true Bool.true (ec41470_7091_1g1_1547 p r)

private theorem ec41470_7091_1g1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_590 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_322 p) (ec41470_7091_1g1_430 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_855 ec41470_7091_1g1_832) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1548 p r (ec41470_7091_1g1_1182 p r)

private theorem ec41470_7091_1g1_1553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_855 ec41470_7091_1g1_832) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1552 p r ((ec41470_7091_1g1_549 p).2.2.2.2.2.2.1 (ec41470_7091_1g1_1122 p))

private theorem ec41470_7091_1g1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_962 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1553 p r)

private theorem ec41470_7091_1g1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_7091_1g1_103 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_732 ec41470_7091_1g1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1450 p r (ec41470_7091_1g1_1439 p r)

private theorem ec41470_7091_1g1_1556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_732 ec41470_7091_1g1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1555 p r (ec41470_7091_1g1_105 p ec41470_7091_1g1_71 ((by decide +kernel))).2.2.1

private theorem ec41470_7091_1g1_1557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_894 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_964 ec41470_7091_1g1_894) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_964 ec41470_7091_1g1_894 Bool.false Bool.true (ec41470_7091_1g1_1554 p r)

private theorem ec41470_7091_1g1_1558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 175658399865958825983999)) ec41470_7091_1g1_848) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_848 Bool.false (nat_lit 175658399865958825983999) (ec41470_7091_1g1_1556 p r)

private theorem ec41470_7091_1g1_1559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_905 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_849 ec41470_7091_1g1_905) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_849 ec41470_7091_1g1_905 Bool.false Bool.false (ec41470_7091_1g1_1558 p r)

private theorem ec41470_7091_1g1_1560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_7091_1g1_1090 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_90 p r)) (Nat.add ec41470_7091_1g1_687 ec41470_7091_1g1_701) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1469 p r (ec41470_7091_1g1_1446 p r)

private theorem ec41470_7091_1g1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_139 p) ec41470_7091_1g1_45) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_743 ec41470_7091_1g1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1407 p r (ec41470_7091_1g1_1494 p r)

private theorem ec41470_7091_1g1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_743 ec41470_7091_1g1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1561 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_7091_1g1_424 p) (ec41470_7091_1g1_93 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_7091_1g1_416 p) ((by decide +kernel))).1 (ec41470_7091_1g1_899 p))

private theorem ec41470_7091_1g1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_960) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_960 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1562 p r)

private theorem ec41470_7091_1g1_1564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1004 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_961 ec41470_7091_1g1_1004) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_961 ec41470_7091_1g1_1004 Bool.false Bool.false (ec41470_7091_1g1_1563 p r)

private theorem ec41470_7091_1g1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_298 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_123 p) (ec41470_7091_1g1_74 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_688 ec41470_7091_1g1_904) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1471 p r (ec41470_7091_1g1_1480 p r)

private theorem ec41470_7091_1g1_1566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_356 p) (ec41470_7091_1g1_379 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_860 ec41470_7091_1g1_802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1539 p r (ec41470_7091_1g1_1286 p r)

private theorem ec41470_7091_1g1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_7091_1g1_340 ec41470_7091_1g1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_699 ec41470_7091_1g1_680) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1470 p r (ec41470_7091_1g1_1481 p r)

private theorem ec41470_7091_1g1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_699 ec41470_7091_1g1_680) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1567 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_7091_1g1_1569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_688 ec41470_7091_1g1_904) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1565 p r ((ec41470_7091_1g1_184 p r).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_7091_1g1_184 p r).1 (ec41470_7091_1g1_824 p) (ec41470_7091_1g1_1066 p r)))

private theorem ec41470_7091_1g1_1570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_860 ec41470_7091_1g1_802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1566 p r ((ec41470_7091_1g1_538 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_7091_1g1_1069 p))

private theorem ec41470_7091_1g1_1571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_926 ec41470_7091_1g1_897) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1423 p r (ec41470_7091_1g1_1500 p r)

private theorem ec41470_7091_1g1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 80814104641535)) ec41470_7091_1g1_842) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_842 Bool.true (nat_lit 80814104641535) (ec41470_7091_1g1_1568 p r)

private theorem ec41470_7091_1g1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_952) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_952 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1569 p r)

private theorem ec41470_7091_1g1_1574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_956) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_956 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1570 p r)

private theorem ec41470_7091_1g1_1575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1017 ec41470_7091_1g1_1031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1017 ec41470_7091_1g1_1031 Bool.false Bool.false (ec41470_7091_1g1_1571 p r)

private theorem ec41470_7091_1g1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_915 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_846 ec41470_7091_1g1_915) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_846 ec41470_7091_1g1_915 Bool.true Bool.false (ec41470_7091_1g1_1572 p r)

private theorem ec41470_7091_1g1_1577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_954 ec41470_7091_1g1_1023) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_954 ec41470_7091_1g1_1023 Bool.false Bool.false (ec41470_7091_1g1_1573 p r)

private theorem ec41470_7091_1g1_1578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_430 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_118 p) (ec41470_7091_1g1_321 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_890 ec41470_7091_1g1_741) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1507 p r (ec41470_7091_1g1_1405 p r)

private theorem ec41470_7091_1g1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_890 ec41470_7091_1g1_741) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1578 p r ((ec41470_7091_1g1_390 p).2.2.2.2.2.2.1 (ec41470_7091_1g1_1111 p))

private theorem ec41470_7091_1g1_1580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_350 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_329 p) ec41470_7091_1g1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_737 ec41470_7091_1g1_883) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1435 p r (ec41470_7091_1g1_1505 p r)

private theorem ec41470_7091_1g1_1581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_737 ec41470_7091_1g1_883) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1580 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_7091_1g1_329 p)).2.1 (ec41470_7091_1g1_100 p ec41470_7091_1g1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 98))).1)

private theorem ec41470_7091_1g1_1582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2693803488051199)) ec41470_7091_1g1_951) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_951 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1579 p r)

private theorem ec41470_7091_1g1_1583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 838860799)) ec41470_7091_1g1_949) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_949 Bool.true (nat_lit 838860799) (ec41470_7091_1g1_1581 p r)

private theorem ec41470_7091_1g1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_959 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_950 ec41470_7091_1g1_959) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_950 ec41470_7091_1g1_959 Bool.true Bool.false (ec41470_7091_1g1_1583 p r)

private theorem ec41470_7091_1g1_1585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_906 ec41470_7091_1g1_916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1499 p r (ec41470_7091_1g1_1484 p r)

private theorem ec41470_7091_1g1_1586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1036 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1016 ec41470_7091_1g1_1036) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1016 ec41470_7091_1g1_1036 Bool.false Bool.false (ec41470_7091_1g1_1585 p r)

private theorem ec41470_7091_1g1_1587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_877 ec41470_7091_1g1_927) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1525 p r (ec41470_7091_1g1_1399 p r)

private theorem ec41470_7091_1g1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1044 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1013 ec41470_7091_1g1_1044) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1013 ec41470_7091_1g1_1044 Bool.false Bool.true (ec41470_7091_1g1_1587 p r)

private theorem ec41470_7091_1g1_1589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_882 ec41470_7091_1g1_921) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1521 p r (ec41470_7091_1g1_1452 p r)

private theorem ec41470_7091_1g1_1590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_354 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_331 p) ec41470_7091_1g1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_723 ec41470_7091_1g1_870) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1457 p r (ec41470_7091_1g1_1526 p r)

private theorem ec41470_7091_1g1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_723 ec41470_7091_1g1_870) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1590 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_7091_1g1_331 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_7091_1g1_62 p) ec41470_7091_1g1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec41470_7091_1g1_1592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 2680334470610943999)) ec41470_7091_1g1_945) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_945 Bool.true (nat_lit 2680334470610943999) (ec41470_7091_1g1_1591 p r)

private theorem ec41470_7091_1g1_1593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_763 ec41470_7091_1g1_762) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1524 p r (ec41470_7091_1g1_1474 p)

private theorem ec41470_7091_1g1_1594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1028 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_948 ec41470_7091_1g1_1028) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_948 ec41470_7091_1g1_1028 Bool.true Bool.true (ec41470_7091_1g1_1592 p r)

private theorem ec41470_7091_1g1_1595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 10522669881599)) ec41470_7091_1g1_878) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_878 Bool.true (nat_lit 10522669881599) (ec41470_7091_1g1_1593 p r)

private theorem ec41470_7091_1g1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_7091_1g1_74 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_8 p r) ec41470_7091_1g1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_749 ec41470_7091_1g1_856) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1400 p r (ec41470_7091_1g1_1546 p r)

private theorem ec41470_7091_1g1_1597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_749 ec41470_7091_1g1_856) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1596 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_7091_1g1_8 p r)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_326 p) (ec41470_7091_1g1_8 p r) (ec41470_7091_1g1_100 p ec41470_7091_1g1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 107))).1 (ec41470_7091_1g1_38 p r)))

private theorem ec41470_7091_1g1_1598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ (nat_lit 41104179199)) ec41470_7091_1g1_941) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r ec41470_7091_1g1_941 Bool.true (nat_lit 41104179199) (ec41470_7091_1g1_1597 p r)

private theorem ec41470_7091_1g1_1599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_694 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_943 ec41470_7091_1g1_694) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_943 ec41470_7091_1g1_694 Bool.true Bool.true (ec41470_7091_1g1_1598 p r)

private theorem ec41470_7091_1g1_1600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_917 ec41470_7091_1g1_857) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1445 p r (ec41470_7091_1g1_1550 p r)

private theorem ec41470_7091_1g1_1601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1027 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1008 ec41470_7091_1g1_1027) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1008 ec41470_7091_1g1_1027 Bool.false Bool.false (ec41470_7091_1g1_1600 p r)

private theorem ec41470_7091_1g1_1602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_895 ec41470_7091_1g1_1020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1514 p r (ec41470_7091_1g1_1523 p r)

private theorem ec41470_7091_1g1_1603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_961 ec41470_7091_1g1_1004) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1564 p r (ec41470_7091_1g1_1428 p r)

private theorem ec41470_7091_1g1_1604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1042 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1035 ec41470_7091_1g1_1042) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1035 ec41470_7091_1g1_1042 Bool.false Bool.false (ec41470_7091_1g1_1603 p r)

private theorem ec41470_7091_1g1_1605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_7091_1g1_393 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_7091_1g1_298 p r) (ec41470_7091_1g1_90 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_682 ec41470_7091_1g1_845) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1479 p r (ec41470_7091_1g1_1560 p r)

private theorem ec41470_7091_1g1_1606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_849 ec41470_7091_1g1_905) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1559 p r (ec41470_7091_1g1_1491 p r)

private theorem ec41470_7091_1g1_1607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_846 ec41470_7091_1g1_915) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1576 p r (ec41470_7091_1g1_1465 p r)

private theorem ec41470_7091_1g1_1608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_888 ec41470_7091_1g1_858) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1517 p r (ec41470_7091_1g1_1549 p r)

private theorem ec41470_7091_1g1_1609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_943 ec41470_7091_1g1_694) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1599 p r (ec41470_7091_1g1_1490 p r)

private theorem ec41470_7091_1g1_1610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1005 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_997 ec41470_7091_1g1_1005) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_997 ec41470_7091_1g1_1005 Bool.true Bool.true (ec41470_7091_1g1_1609 p r)

private theorem ec41470_7091_1g1_1611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_873 ec41470_7091_1g1_1012) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1535 p r (ec41470_7091_1g1_1589 p r)

private theorem ec41470_7091_1g1_1612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_920 ec41470_7091_1g1_1006) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1460 p r (ec41470_7091_1g1_1606 p r)

private theorem ec41470_7091_1g1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_868 ec41470_7091_1g1_881) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1551 p r (ec41470_7091_1g1_1595 p r)

private theorem ec41470_7091_1g1_1614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_950 ec41470_7091_1g1_959) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1584 p r (ec41470_7091_1g1_1574 p r)

private theorem ec41470_7091_1g1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_874 ec41470_7091_1g1_1003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1534 p r (ec41470_7091_1g1_1608 p r)

private theorem ec41470_7091_1g1_1616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1010 ec41470_7091_1g1_1007) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1298 p r (ec41470_7091_1g1_1613 p r)

private theorem ec41470_7091_1g1_1617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1016 ec41470_7091_1g1_1036) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1586 p r (ec41470_7091_1g1_1602 p r)

private theorem ec41470_7091_1g1_1618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1059 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1054 ec41470_7091_1g1_1059) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1054 ec41470_7091_1g1_1059 Bool.false Bool.true (ec41470_7091_1g1_1617 p r)

private theorem ec41470_7091_1g1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1019 ec41470_7091_1g1_1033) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1537 p r (ec41470_7091_1g1_1611 p r)

private theorem ec41470_7091_1g1_1620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1017 ec41470_7091_1g1_1031) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1575 p r (ec41470_7091_1g1_1612 p r)

private theorem ec41470_7091_1g1_1621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1051 ec41470_7091_1g1_1049) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1051 ec41470_7091_1g1_1049 Bool.false Bool.false (ec41470_7091_1g1_1620 p r)

private theorem ec41470_7091_1g1_1622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_948 ec41470_7091_1g1_1028) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1594 p r (ec41470_7091_1g1_1614 p r)

private theorem ec41470_7091_1g1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_997 ec41470_7091_1g1_1005) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1610 p r (ec41470_7091_1g1_1607 p r)

private theorem ec41470_7091_1g1_1624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1053 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1038 ec41470_7091_1g1_1053) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1038 ec41470_7091_1g1_1053 Bool.true Bool.false (ec41470_7091_1g1_1623 p r)

private theorem ec41470_7091_1g1_1625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1008 ec41470_7091_1g1_1027) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1601 p r (ec41470_7091_1g1_1615 p r)

private theorem ec41470_7091_1g1_1626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1013 ec41470_7091_1g1_1044) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1588 p r (ec41470_7091_1g1_1622 p r)

private theorem ec41470_7091_1g1_1627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1038 ec41470_7091_1g1_1053) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1624 p r (ec41470_7091_1g1_1619 p r)

private theorem ec41470_7091_1g1_1628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1080 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1077 ec41470_7091_1g1_1080) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1077 ec41470_7091_1g1_1080 Bool.true Bool.false (ec41470_7091_1g1_1627 p r)

private theorem ec41470_7091_1g1_1629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1051 ec41470_7091_1g1_1049) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1621 p r (ec41470_7091_1g1_1625 p r)

private theorem ec41470_7091_1g1_1630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1054 ec41470_7091_1g1_1059) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1618 p r (ec41470_7091_1g1_1626 p r)

private theorem ec41470_7091_1g1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1106 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1103 ec41470_7091_1g1_1106) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r ec41470_7091_1g1_1103 ec41470_7091_1g1_1106 Bool.true Bool.true (ec41470_7091_1g1_1630 p r)

private theorem ec41470_7091_1g1_1632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1077 ec41470_7091_1g1_1080) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1628 p r (ec41470_7091_1g1_1629 p r)

private theorem ec41470_7091_1g1_1633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) ec41470_7091_1g1_1131 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add ec41470_7091_1g1_1114 ec41470_7091_1g1_1131) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1186 p r (ec41470_7091_1g1_1632 p r)

private theorem ec41470_7091_1g1_1634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1095 p r

private theorem ec41470_7091_1g1_1636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_7091_1g1_1090 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_7091_1g1_1092 p r

private theorem ec41470_7091_1g1_1637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real Real.instLE (ec41470_7091_1g1_373 p r) (ec41470_7091_1g1_716 p)) → @LT.lt Real Real.instLT (ec41470_7091_1g1_716 p) (ec41470_7091_1g1_1635 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real Real.instLE (ec41470_7091_1g1_373 p r) (ec41470_7091_1g1_716 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_7091_1g1_1635 p r) (ec41470_7091_1g1_716 p) h

private theorem ec41470_7091_1g1_1638_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (@LE.le Real Real.instLE (ec41470_7091_1g1_373 p r) (ec41470_7091_1g1_716 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (@LE.le Real Real.instLE (ec41470_7091_1g1_373 p r) (ec41470_7091_1g1_716 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 90886812) ec41470_7091_1g1_363 (ec41470_7091_1g1_958 p r) (Nat.add ec41470_7091_1g1_993 ec41470_7091_1g1_1030) (ec41470_7091_1g1_1317 p r (ec41470_7091_1g1_1247 p r (ec41470_7091_1g1_1207 p r (ec41470_7091_1g1_1221 p r (ec41470_7091_1g1_992 p r ec41470_7091_1g1_750 Bool.false (nat_lit 3199) (ec41470_7091_1g1_1208 p r (ec41470_7091_1g1_88 (ec41470_7091_1g1_330 p) (ec41470_7091_1g1_8 p r) (ec41470_7091_1g1_1065 p) (ec41470_7091_1g1_1504 p r (ec41470_7091_1g1_1633 p r (ec41470_7091_1g1_1631 p r (ec41470_7091_1g1_1636 p r ec41470_7091_1g1_1071 ec41470_7091_1g1_1061 Bool.false Bool.true (ec41470_7091_1g1_1604 p r (ec41470_7091_1g1_1577 p r (ec41470_7091_1g1_1636 p r ec41470_7091_1g1_913 ec41470_7091_1g1_955 Bool.false Bool.false (ec41470_7091_1g1_1634 p r ec41470_7091_1g1_908 Bool.false (nat_lit 2693803488051199) (ec41470_7091_1g1_1605 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_7091_1g1_271 p r) (ec41470_7091_1g1_40 p r)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_726 p) (ec41470_7091_1g1_1635 p r) ((ec41470_7091_1g1_709 p).1 ((ec41470_7091_1g1_549 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_310 p) (ec41470_7091_1g1_1068 p)) ((ec41470_7091_1g1_390 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 ((ec41470_7091_1g1_227 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_7091_1g1_553 p))))) ((ec41470_7091_1g1_443 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 36) ec41470_7091_1g1_76 (ec41470_7091_1g1_527 p) ec41470_7091_1g1_442 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_424 p) (nat_lit 0) ec41470_7091_1g1_121 (ec41470_7091_1g1_569 p) (ec41470_7091_1g1_887 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec41470_7091_1g1_693 p Bool.false Bool.false (ec41470_7091_1g1_615 p Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_7091_1g1_555 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_7091_1g1_93 p) (nat_lit 0) ec41470_7091_1g1_170 (ec41470_7091_1g1_573 p) (ec41470_7091_1g1_815 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec41470_7091_1g1_28 p)).1)) (ec41470_7091_1g1_1026 p))))) (ec41470_7091_1g1_1637 p r h))))) (ec41470_7091_1g1_1582 p r)))) (ec41470_7091_1g1_1636 p r ec41470_7091_1g1_1022 ec41470_7091_1g1_1040 Bool.true Bool.true (ec41470_7091_1g1_1557 p r (ec41470_7091_1g1_1634 p r ec41470_7091_1g1_889 Bool.true (nat_lit 2693803488051199) (ec41470_7091_1g1_1495 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_7091_1g1_726 p) (ec41470_7091_1g1_1635 p r) (ec41470_7091_1g1_1637 p r h) (ec41470_7091_1g1_1134 p))))) (ec41470_7091_1g1_1616 p r))))))))))))) ((by decide +kernel))

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_1638_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_1638_q842_oai
