-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:53:17.955324+00:00
-- url     : https://prove2.me/submissions/669e94e1-1a97-481f-a5d7-0d0eef0d4351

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
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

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

private theorem ec41470_3400_1_0 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).2

private theorem ec41470_3400_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).1

private theorem ec41470_3400_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).1

private theorem ec41470_3400_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).2

private theorem ec41470_3400_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (@LE.le Real Real.instLE (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_1 p)

private theorem ec41470_3400_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_66 p).2.2

private theorem ec41470_3400_1_123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).1

private theorem ec41470_3400_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).2

private theorem ec41470_3400_1_131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_124 p).1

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

private theorem ec41470_3400_1_189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_111 p)

private theorem ec41470_3400_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (ec41470_3400_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_87 p)

private theorem ec41470_3400_1_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113

private theorem ec41470_3400_1_225 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_82 p) → @LE.le Real Real.instLE (ec41470_3400_1_82 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec41470_3400_1_352 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1_359 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_69 p ec41470_3400_1_91 ((by decide +kernel))).2

private theorem ec41470_3400_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_94 ((by decide +kernel))).2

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

private theorem ec41470_3400_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3400_1_486 ec41470_3400_1_103) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3400_1_103) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3400_1_103) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3400_1_486 ec41470_3400_1_103 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3400_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1_16 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1_466 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1_16 p) (ec41470_3400_1_466 p) (ec41470_3400_1_124 p).2.1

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

private theorem ec41470_3400_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_723 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_723 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1_723 p)

private theorem ec41470_3400_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1_468 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1_144 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_514 p) → @LE.le Real Real.instLE (ec41470_3400_1_514 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_553 p) → @LE.le Real Real.instLE (ec41470_3400_1_553 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_553 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)

private theorem ec41470_3400_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_522 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1_535 p) (ec41470_3400_1_55 p)

private theorem ec41470_3400_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) ec41470_3400_1_89 (ec41470_3400_1_828 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_160 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_172 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_89 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_182 (ec41470_3400_1_828 p)

private theorem ec41470_3400_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_518 p) (ec41470_3400_1_87 p) (ec41470_3400_1_536 p) (ec41470_3400_1_0 p)

private theorem ec41470_3400_1_910 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_913 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_110 ec41470_3400_1_850 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850

private theorem ec41470_3400_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_198 p ec41470_3400_1_113 ((by decide +kernel))).2.1 (ec41470_3400_1_888 p)

private theorem ec41470_3400_1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 8) (ec41470_3400_1_156 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_3400_1_638 p)

private theorem ec41470_3400_1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_948 p) → @LE.le Real Real.instLE (ec41470_3400_1_948 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_102 p) → @LE.le Real Real.instLE (ec41470_3400_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_948 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_102 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)

private theorem ec41470_3400_1_1004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LT.lt Real Real.instLT (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_730 p) → @LE.le Real Real.instLE (ec41470_3400_1_730 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_690 p) → @LE.le Real Real.instLE (ec41470_3400_1_690 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_730 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_690 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)

private theorem ec41470_3400_1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_481 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_3400_1_360 p).1 (ec41470_3400_1_861 p)) (ec41470_3400_1_576 p)

private theorem ec41470_3400_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_1037 p) ec41470_3400_1_512) (ec41470_3400_1_1037 p) Bool.false (nat_lit 1) (nat_lit 6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3400_1_1037 p) ec41470_3400_1_512 Bool.false (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3400_1_484 Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 6)))

private theorem ec41470_3400_1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) ec41470_3400_1_13 (ec41470_3400_1_336 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1_181 (ec41470_3400_1_828 p) ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)

private theorem ec41470_3400_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_355 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1_94) (ec41470_3400_1_102 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1_94 ((by decide +kernel))).2.1 (ec41470_3400_1_1244 p)) (ec41470_3400_1_66 p).1

private theorem ec41470_3400_1_1446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_319 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915

private theorem ec41470_3400_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_513 p) (ec41470_3400_1_156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_514 p) (ec41470_3400_1_513 p) (ec41470_3400_1_975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_513 p) (ec41470_3400_1_514 p) (ec41470_3400_1_203 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_156 p) (ec41470_3400_1_513 p) (ec41470_3400_1_628 p))

private theorem ec41470_3400_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_657 p) (ec41470_3400_1_156 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1_638 p) ((by decide +kernel))).1 (ec41470_3400_1_1619 p)

private theorem ec41470_3400_1_2075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_3400_1_609 p (ec41470_3400_1_723 p)) (ec41470_3400_1_948 p) (ec41470_3400_1_1034 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_723 p) (ec41470_3400_1_693 p) (ec41470_3400_1_844 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_525 p) (ec41470_3400_1_731 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_3400_1_514 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_3400_1_844 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) (ec41470_3400_1_693 p) (ec41470_3400_1_1034 p) (ec41470_3400_1_731 p) (ec41470_3400_1_525 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_3400_1_514 p) (ec41470_3400_1_844 p) ec41470_3400_1_140 (ec41470_3400_1_844 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_3400_1_844 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_3400_1_860 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_723 p) (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_553 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_3400_1_2079 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3400_1_110 ec41470_3400_1_850 (Nat.add ec41470_3400_1_348 ec41470_3400_1_485) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (nat_lit 0) (ec41470_3400_1_132 ec41470_3400_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3400_1_911) (ec41470_3400_1_913 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1_911 ec41470_3400_1_348 ec41470_3400_1_485 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1_911 ec41470_3400_1_255 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1_911 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3400_1_911) (ec41470_3400_1_910 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1_911 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3400_1_140) ec41470_3400_1_702 ec41470_3400_1_279 ec41470_3400_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1_911 ec41470_3400_1_140 ec41470_3400_1_183 (nat_lit 10000000000) (ec41470_3400_1_913 (nat_lit 1) ec41470_3400_1_140 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1_1446)) (ec41470_3400_1_910 ec41470_3400_1_5 ec41470_3400_1_702 ec41470_3400_1_319 ec41470_3400_1_915) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3400_1_702 ec41470_3400_1_140 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3400_1_625)))

private theorem ec41470_3400_1_2085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_111 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_702 (ec41470_3400_1_111 p) ec41470_3400_1_2079 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3400_1_2095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_468 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_144 p) (ec41470_3400_1_468 p) ((ec41470_3400_1_78 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_111 p) (ec41470_3400_1_1 p) (ec41470_3400_1_2085 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_1 p) (ec41470_3400_1_111 p) (ec41470_3400_1_131 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) (ec41470_3400_1_811 p))

private theorem ec41470_3400_1_2099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_514 p) (ec41470_3400_1_553 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_835 p).1 (ec41470_3400_1_975 p) ((ec41470_3400_1_549 p).2.1 ((ec41470_3400_1_433 p).1 (ec41470_3400_1_2085 p)))

private theorem ec41470_3400_1_2229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_948 p) (ec41470_3400_1_102 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_981 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_860 p) (ec41470_3400_1_948 p) (ec41470_3400_1_2099 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_948 p) (ec41470_3400_1_860 p) (ec41470_3400_1_2075 p))) (ec41470_3400_1_1414 p)

private theorem ec41470_3400_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_82 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_241 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_1024 p) (ec41470_3400_1_82 p) (ec41470_3400_1_2229 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1_82 p) (ec41470_3400_1_1024 p) (ec41470_3400_1_123 p))) (ec41470_3400_1_1244 p)

private theorem ec41470_3400_1_2258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_461 p) (ec41470_3400_1_405 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_680 p).1 (ec41470_3400_1_2095 p) (ec41470_3400_1_2234 p)

private theorem ec41470_3400_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1_730 p) (ec41470_3400_1_690 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_1004 p).1 (ec41470_3400_1_2258 p) ((ec41470_3400_1_685 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_3400_1_89 (ec41470_3400_1_828 p) (Nat.add ec41470_3400_1_349 ec41470_3400_1_467) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_657 p) (nat_lit 0) ec41470_3400_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1_870 p)) (ec41470_3400_1_864 p ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_870 p) ec41470_3400_1_349 ec41470_3400_1_467 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_870 p) ec41470_3400_1_260 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_870 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_156 p) (nat_lit 0) ec41470_3400_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_870 p)) (ec41470_3400_1_874 p (nat_lit 1) (ec41470_3400_1_156 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1398 p)) (ec41470_3400_1_1619 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_870 p) (ec41470_3400_1_222 p) (ec41470_3400_1_657 p) ec41470_3400_1_239 ec41470_3400_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_870 p) (ec41470_3400_1_156 p) ec41470_3400_1_177 (nat_lit 8) (ec41470_3400_1_864 p (nat_lit 1) (ec41470_3400_1_156 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1_1398 p))) (ec41470_3400_1_874 p ec41470_3400_1_13 (ec41470_3400_1_657 p) (ec41470_3400_1_336 p) (ec41470_3400_1_863 p)) (ec41470_3400_1_979 p)))))

private theorem ec41470_3400_1_2272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1037 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 6))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1_1212 p) (ec41470_3400_1_1037 p) Bool.false (nat_lit 1) (nat_lit 6) (ec41470_3400_1_1303 p) ((by decide +kernel))).1 (ec41470_3400_1_2268 p)

private theorem ec41470_3400_1g1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1g1_26 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec41470_3400_1g1_36 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 6)

private theorem ec41470_3400_1g1_52 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_7 p).2

private theorem ec41470_3400_1g1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_7 p).1

private theorem ec41470_3400_1g1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1g1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_52 p).2

private theorem ec41470_3400_1g1_76 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_2 p)

private theorem ec41470_3400_1g1_93 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_59 p).2.2

private theorem ec41470_3400_1g1_110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).2

private theorem ec41470_3400_1g1_112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).1

private theorem ec41470_3400_1g1_113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_76 p).1

private theorem ec41470_3400_1g1_130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (@LT.lt Real Real.instLT (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1g1_81 p)

private theorem ec41470_3400_1g1_133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_110 p).1

private theorem ec41470_3400_1g1_143 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1g1_124 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_124 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1g1_124

private theorem ec41470_3400_1g1_144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_84 p)

private theorem ec41470_3400_1g1_150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1g1_81 p)

private theorem ec41470_3400_1g1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_77 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1g1_77 p)

private theorem ec41470_3400_1g1_179 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_3400_1g1_189 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec41470_3400_1g1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1g1_108)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1g1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1g1_108

private theorem ec41470_3400_1g1_290 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1g1_292 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3400_1g1_296 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3400_1g1_297 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_3400_1g1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_101)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_101)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_101) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_101 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_83 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_300 p).2.1

private theorem ec41470_3400_1g1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_86 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_82 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_133 p)

private theorem ec41470_3400_1g1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_357 p).2.1

private theorem ec41470_3400_1g1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_358 p).2.1

private theorem ec41470_3400_1g1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) ec41470_3400_1g1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_167 p ec41470_3400_1g1_73 ((by decide +kernel))).2.2.1

private theorem ec41470_3400_1g1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_432 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_432 p))) (ec41470_3400_1g1_432 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_432 p)

private theorem ec41470_3400_1g1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_435 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1g1_435 p)

private theorem ec41470_3400_1g1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_434 p))) (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_434 p)

private theorem ec41470_3400_1g1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_434 p))) (ec41470_3400_1g1_434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_453 p).2

private theorem ec41470_3400_1g1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_432 p))) (ec41470_3400_1g1_432 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_449 p).2

private theorem ec41470_3400_1g1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_432 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_449 p).1

private theorem ec41470_3400_1g1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_453 p).1

private theorem ec41470_3400_1g1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_433 p)

private theorem ec41470_3400_1g1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_458 p).1

private theorem ec41470_3400_1g1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_80 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_80 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_387 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_387 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)

private theorem ec41470_3400_1g1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_389 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_389 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_389 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_389 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_389 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_389 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_389 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_389 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_389 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_389 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_389 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_84 p) (ec41470_3400_1g1_389 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_389 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_144 p (ec41470_3400_1g1_389 p)

private theorem ec41470_3400_1g1_529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3400_1g1_398 ec41470_3400_1g1_90) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3400_1g1_90) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3400_1g1_90) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3400_1g1_398 ec41470_3400_1g1_90 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3400_1g1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1g1_13 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1g1_402 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1g1_13 p) (ec41470_3400_1g1_402 p) (ec41470_3400_1g1_110 p).2.1

private theorem ec41470_3400_1g1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_403 (ec41470_3400_1g1_140 p)) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1g1_403 (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec41470_3400_1g1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_557 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_557 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_557 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_557 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_557 p)

private theorem ec41470_3400_1g1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_580 p).1

private theorem ec41470_3400_1g1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_432 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1g1_432 p)).2.1 (ec41470_3400_1g1_130 p ec41470_3400_1g1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec41470_3400_1g1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_434 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3400_1g1_434 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec41470_3400_1g1_77 p) ec41470_3400_1g1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec41470_3400_1g1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_612 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_612 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_q842 (ec41470_3400_1g1_612 p)

private theorem ec41470_3400_1g1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1g1_385 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1g1_122 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1g1_143 (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1g1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_435 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_435 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_475 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_475 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)

private theorem ec41470_3400_1g1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_381 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_381 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_539 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_539 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)

private theorem ec41470_3400_1g1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_440 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1g1_457 p) (ec41470_3400_1g1_53 p)

private theorem ec41470_3400_1g1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_431 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_191 p)

private theorem ec41470_3400_1g1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_440 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_440 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1g1_53 p) (ec41470_3400_1g1_457 p)

private theorem ec41470_3400_1g1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p)

private theorem ec41470_3400_1g1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_446 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_446 p) (ec41470_3400_1g1_77 p) (ec41470_3400_1g1_26 p) (ec41470_3400_1g1_456 p)

private theorem ec41470_3400_1g1_770 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_773 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_775 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_100 ec41470_3400_1g1_712 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712

private theorem ec41470_3400_1g1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_431 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_140 p) (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_532 p)

private theorem ec41470_3400_1g1_823 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_3400_1g1_594 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_3400_1g1_529

private theorem ec41470_3400_1g1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) ec41470_3400_1g1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_167 p ec41470_3400_1g1_108 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_446 p) (ec41470_3400_1g1_77 p) (ec41470_3400_1g1_456 p) (ec41470_3400_1g1_26 p))

private theorem ec41470_3400_1g1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_807 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_807 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_84 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_84 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)

private theorem ec41470_3400_1g1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_385 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_122 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_678 p)

private theorem ec41470_3400_1g1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_870 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_112 p)

private theorem ec41470_3400_1g1_958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LT.lt Real Real.instLT (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_742 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_742 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_584 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_584 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)

private theorem ec41470_3400_1g1_1185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (ec41470_3400_1g1_1175 p) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_1175 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_3400_1g1_1175 p)

private theorem ec41470_3400_1g1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_987 p) ec41470_3400_1g1_429) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 6) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3400_1g1_987 p) ec41470_3400_1g1_429 Bool.false (nat_lit 1) (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3400_1g1_383 Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 6)))

private theorem ec41470_3400_1g1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_11 (ec41470_3400_1g1_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)

private theorem ec41470_3400_1g1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_84 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_291 (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1g1_82) (ec41470_3400_1g1_84 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec41470_3400_1g1_82 ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_399 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec41470_3400_1g1_55 p ec41470_3400_1g1_103 ((by decide +kernel))).2.1 (ec41470_3400_1g1_720 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3400_1g1_399 p) (ec41470_3400_1g1_52 p).1))) (ec41470_3400_1g1_59 p).1

private theorem ec41470_3400_1g1_1381 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_0 ec41470_3400_1g1_279 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279 ec41470_3400_1g1_775

private theorem ec41470_3400_1g1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)

private theorem ec41470_3400_1g1_1524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_85 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)

private theorem ec41470_3400_1g1_1525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_85 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p)

private theorem ec41470_3400_1g1_1569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_140 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_834 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_191 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_140 p) (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_532 p))

private theorem ec41470_3400_1g1_1753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 1) (ec41470_3400_1g1_548 p) ((by decide +kernel))).1 (ec41470_3400_1g1_1569 p)

private theorem ec41470_3400_1g1_1962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_39 (ec41470_3400_1g1_1201 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)

private theorem ec41470_3400_1g1_2081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_475 p) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_q842 (ec41470_3400_1g1_530 p (ec41470_3400_1g1_612 p)) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_592 p) (ec41470_3400_1g1_701 p) (ec41470_3400_1g1_882 p) (ec41470_3400_1g1_452 p) (ec41470_3400_1g1_617 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_q842 (ec41470_3400_1g1_435 p) ec41470_3400_1g1_124 (ec41470_3400_1g1_701 p) (ec41470_3400_1g1_701 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_q842 (ec41470_3400_1g1_701 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_q842 (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_701 p) (ec41470_3400_1g1_592 p) (ec41470_3400_1g1_882 p) (ec41470_3400_1g1_617 p) (ec41470_3400_1g1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_q842 (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_701 p) ec41470_3400_1g1_124 (ec41470_3400_1g1_701 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_q842 (ec41470_3400_1g1_701 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec41470_3400_1g1_723 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_612 p) (ec41470_3400_1g1_475 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1g1_143 (ec41470_3400_1g1_475 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))

private theorem ec41470_3400_1g1_2089 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_594 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3400_1g1_100 ec41470_3400_1g1_712 (Nat.add ec41470_3400_1g1_294 ec41470_3400_1g1_400) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_594 (nat_lit 0) (ec41470_3400_1g1_135 ec41470_3400_1g1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3400_1g1_776) (ec41470_3400_1g1_773 ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279 ec41470_3400_1g1_775) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3400_1g1_776 ec41470_3400_1g1_294 ec41470_3400_1g1_400 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3400_1g1_776 ec41470_3400_1g1_229 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3400_1g1_776 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_170 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3400_1g1_776) (ec41470_3400_1g1_770 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1g1_1381) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3400_1g1_776 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3400_1g1_124) ec41470_3400_1g1_594 ec41470_3400_1g1_215 ec41470_3400_1g1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3400_1g1_776 ec41470_3400_1g1_124 ec41470_3400_1g1_145 (nat_lit 10000000000) (ec41470_3400_1g1_773 (nat_lit 1) ec41470_3400_1g1_124 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3400_1g1_1381)) (ec41470_3400_1g1_770 ec41470_3400_1g1_0 ec41470_3400_1g1_594 ec41470_3400_1g1_279 ec41470_3400_1g1_775) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3400_1g1_594 ec41470_3400_1g1_124 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3400_1g1_529)))

private theorem ec41470_3400_1g1_2091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3400_1g1_594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_3400_1g1_594 (ec41470_3400_1g1_81 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_3400_1g1_2089

private theorem ec41470_3400_1g1_2092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_81 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_594 (ec41470_3400_1g1_81 p) ec41470_3400_1g1_2089 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3400_1g1_2098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_723 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_2081 p)

private theorem ec41470_3400_1g1_2109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_698 p).1 (ec41470_3400_1g1_834 p) ((ec41470_3400_1g1_458 p).2.1 ((ec41470_3400_1g1_358 p).1 (ec41470_3400_1g1_2092 p)))

private theorem ec41470_3400_1g1_2111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_475 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_475 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_698 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2109 p)

private theorem ec41470_3400_1g1_2177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)

private theorem ec41470_3400_1g1_2179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)

private theorem ec41470_3400_1g1_2181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)

private theorem ec41470_3400_1g1_2183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4069718705985286480145332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4069718705985286480145332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4069718705985286480145332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)

private theorem ec41470_3400_1g1_2189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_2184 p)

private theorem ec41470_3400_1g1_2211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_61 ec41470_3400_1g1_1077 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_61) (Nat.mul n ec41470_3400_1g1_1077) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2192 p ec41470_3400_1g1_61 ec41470_3400_1g1_1077

private theorem ec41470_3400_1g1_2214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_420 ec41470_3400_1g1_984 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_420) (Nat.mul n ec41470_3400_1g1_984) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2192 p ec41470_3400_1g1_420 ec41470_3400_1g1_984

private theorem ec41470_3400_1g1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_837 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_2109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_723 p) (ec41470_3400_1g1_2081 p))) (ec41470_3400_1g1_1343 p)

private theorem ec41470_3400_1g1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_807 p) (ec41470_3400_1g1_84 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_807 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_84 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_837 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2259 p)

private theorem ec41470_3400_1g1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_487 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_2259 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_112 p))) ((ec41470_3400_1g1_300 p).1 (ec41470_3400_1g1_720 p))

private theorem ec41470_3400_1g1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_387 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_387 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_487 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2264 p)

private theorem ec41470_3400_1g1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_707 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_385 p) ((ec41470_3400_1g1_76 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_2092 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_133 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_678 p))) (ec41470_3400_1g1_2264 p)

private theorem ec41470_3400_1g1_2287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_381 p) (ec41470_3400_1g1_539 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_381 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_539 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_707 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2286 p)

private theorem ec41470_3400_1g1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_958 p).1 (ec41470_3400_1g1_2286 p) ((ec41470_3400_1g1_580 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec41470_3400_1g1_78 (ec41470_3400_1g1_690 p) (Nat.add ec41470_3400_1g1_293 ec41470_3400_1g1_396) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_557 p) (nat_lit 0) (ec41470_3400_1g1_118 ec41470_3400_1g1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1g1_727 p)) (ec41470_3400_1g1_733 p ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_727 p) ec41470_3400_1g1_293 ec41470_3400_1g1_396 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_727 p) ec41470_3400_1g1_219 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_727 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_140 p) (nat_lit 0) ec41470_3400_1g1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_727 p)) (ec41470_3400_1g1_729 p (nat_lit 1) (ec41470_3400_1g1_140 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1g1_1318 p)) (ec41470_3400_1g1_1569 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_727 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec41470_3400_1g1_140 p)) (ec41470_3400_1g1_557 p) ec41470_3400_1g1_233 ec41470_3400_1g1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_727 p) (ec41470_3400_1g1_140 p) ec41470_3400_1g1_160 (nat_lit 8) (ec41470_3400_1g1_733 p (nat_lit 1) (ec41470_3400_1g1_140 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec41470_3400_1g1_1318 p))) (ec41470_3400_1g1_729 p ec41470_3400_1g1_11 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_282 p) (ec41470_3400_1g1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_557 p) (ec41470_3400_1g1_140 p) Bool.false (nat_lit 8) (nat_lit 0) (ec41470_3400_1g1_548 p))))))

private theorem ec41470_3400_1g1_2295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3400_1g1_742 p) (ec41470_3400_1g1_584 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_742 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_584 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_958 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3400_1g1_2293 p)

private theorem ec41470_3400_1g1_2296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_1175 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_987 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 6))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3400_1g1_1175 p) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 6) (ec41470_3400_1g1_1276 p) ((by decide +kernel))).1 (ec41470_3400_1g1_2293 p)

private theorem ec41470_3400_1g1_2297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_898 (ec41470_3400_1g1_2164 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_898 (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_2164 p) (ec41470_3400_1g1_2181 p)

private theorem ec41470_3400_1g1_2301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2168 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2266 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2168 ec41470_3400_1g1_2266) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_2168 ec41470_3400_1g1_2266

private theorem ec41470_3400_1g1_2302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2266 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2168 ec41470_3400_1g1_2266) (Bool.or Bool.false t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2301 p Bool.false

private theorem ec41470_3400_1g1_2304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2266 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2168 ec41470_3400_1g1_2266) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2302 p Bool.true

private theorem ec41470_3400_1g1_2340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_464 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_1387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p (ec41470_3400_1g1_464 p) ec41470_3400_1g1_1387 (nat_lit 65536) (ec41470_3400_1g1_2177 p ec41470_3400_1g1_898 (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_2164 p) (ec41470_3400_1g1_2181 p))

private theorem ec41470_3400_1g1_2343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_1517 p) (Nat.add ec41470_3400_1g1_274 ec41470_3400_1g1_393) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_1517 p) ec41470_3400_1g1_274 ec41470_3400_1g1_393 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_1517 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1004 p) (nat_lit 0) ec41470_3400_1g1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_1517 p)) (ec41470_3400_1g1_1525 p ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)) (ec41470_3400_1g1_2293 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_1517 p) (ec41470_3400_1g1_1004 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec41470_3400_1g1_1175 p)) ec41470_3400_1g1_236 ec41470_3400_1g1_204 (ec41470_3400_1g1_1524 p ec41470_3400_1g1_39 (ec41470_3400_1g1_1004 p) (ec41470_3400_1g1_1201 p) (ec41470_3400_1g1_1523 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_1517 p) (ec41470_3400_1g1_1175 p) ec41470_3400_1g1_146 (nat_lit 6) (ec41470_3400_1g1_1525 p (nat_lit 1) (ec41470_3400_1g1_1175 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1g1_1962 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_1175 p) (ec41470_3400_1g1_987 p) Bool.false (nat_lit 1) (nat_lit 5) (ec41470_3400_1g1_1276 p)))

private theorem ec41470_3400_1g1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1175 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 28) ec41470_3400_1g1_85 (ec41470_3400_1g1_1510 p) (Nat.add ec41470_3400_1g1_274 ec41470_3400_1g1_393) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_1175 p) (nat_lit 0) (ec41470_3400_1g1_137 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3400_1g1_1517 p)) (ec41470_3400_1g1_1524 p (nat_lit 1) (ec41470_3400_1g1_1175 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec41470_3400_1g1_1962 p)) (nat_lit 5) ((by decide +kernel)) (ec41470_3400_1g1_2343 p)

private theorem ec41470_3400_1g1_2372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_889) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_889 ec41470_3400_1g1_54 (ec41470_3400_1g1_2159 p) (ec41470_3400_1g1_2297 p)

private theorem ec41470_3400_1g1_2373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_889 (ec41470_3400_1g1_2159 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_889 ec41470_3400_1g1_54 (ec41470_3400_1g1_2159 p) (ec41470_3400_1g1_2297 p)

private theorem ec41470_3400_1g1_2376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_889) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_889 ec41470_3400_1g1_54 (ec41470_3400_1g1_2159 p) (ec41470_3400_1g1_2297 p)

private theorem ec41470_3400_1g1_2379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2278 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2291 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2278 ec41470_3400_1g1_2291) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_2278 ec41470_3400_1g1_2291

private theorem ec41470_3400_1g1_2380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_2338 Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 ec41470_3400_1g1_2338) Bool.true → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_2338

private theorem ec41470_3400_1g1_2384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2278 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2291 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2278 ec41470_3400_1g1_2291) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2379 p Bool.true

private theorem ec41470_3400_1g1_2386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2278 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2291 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2278 ec41470_3400_1g1_2291) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2384 p Bool.true

private theorem ec41470_3400_1g1_2391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_552 p) ec41470_3400_1g1_1490 → @LT.lt Real Real.instLT (ec41470_3400_1g1_491 p) (ec41470_3400_1g1_552 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1394 ec41470_3400_1g1_1490) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2191 p (ec41470_3400_1g1_491 p) (ec41470_3400_1g1_552 p) ec41470_3400_1g1_1394 ec41470_3400_1g1_1490 (ec41470_3400_1g1_2340 p)

private theorem ec41470_3400_1g1_2432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_881 (ec41470_3400_1g1_2156 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_881 (ec41470_3400_1g1_425 p) (ec41470_3400_1g1_2156 p) (ec41470_3400_1g1_2373 p)

private theorem ec41470_3400_1g1_2433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_881) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_881 (ec41470_3400_1g1_425 p) (ec41470_3400_1g1_2156 p) (ec41470_3400_1g1_2373 p)

private theorem ec41470_3400_1g1_2434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_425 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_881) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_881 (ec41470_3400_1g1_425 p) (ec41470_3400_1g1_2156 p) (ec41470_3400_1g1_2373 p)

private theorem ec41470_3400_1g1_2451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 610) (ec41470_3400_1g1_63 p)) ec41470_3400_1g1_1249 → @Eq Real (ec41470_3400_1g1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 610) (ec41470_3400_1g1_63 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1370 ec41470_3400_1g1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p (ec41470_3400_1g1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 610) (ec41470_3400_1g1_63 p)) ec41470_3400_1g1_1370 ec41470_3400_1g1_1249 (ec41470_3400_1g1_2434 p)

private theorem ec41470_3400_1g1_2457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_861) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_861 ec41470_3400_1g1_60 (ec41470_3400_1g1_2151 p) (ec41470_3400_1g1_2432 p)

private theorem ec41470_3400_1g1_2458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_861) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_861 ec41470_3400_1g1_60 (ec41470_3400_1g1_2151 p) (ec41470_3400_1g1_2432 p)

private theorem ec41470_3400_1g1_2460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_861 (ec41470_3400_1g1_2151 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_861 ec41470_3400_1g1_60 (ec41470_3400_1g1_2151 p) (ec41470_3400_1g1_2432 p)

private theorem ec41470_3400_1g1_2484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_563 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_852 (ec41470_3400_1g1_563 p) (ec41470_3400_1g1_2143 p) (ec41470_3400_1g1_2460 p)

private theorem ec41470_3400_1g1_2485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_852 (ec41470_3400_1g1_2143 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_852 (ec41470_3400_1g1_563 p) (ec41470_3400_1g1_2143 p) (ec41470_3400_1g1_2460 p)

private theorem ec41470_3400_1g1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_852) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_852 (ec41470_3400_1g1_563 p) (ec41470_3400_1g1_2143 p) (ec41470_3400_1g1_2460 p)

private theorem ec41470_3400_1g1_2494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_425 p)) ec41470_3400_1g1_1712 → @Eq Real (ec41470_3400_1g1_563 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_425 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1352 ec41470_3400_1g1_1712) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p (ec41470_3400_1g1_563 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_425 p)) ec41470_3400_1g1_1352 ec41470_3400_1g1_1712 (ec41470_3400_1g1_2484 p)

private theorem ec41470_3400_1g1_2499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_835) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_835 ec41470_3400_1g1_58 (ec41470_3400_1g1_2137 p) (ec41470_3400_1g1_2485 p)

private theorem ec41470_3400_1g1_2501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_835 (ec41470_3400_1g1_2137 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_835 ec41470_3400_1g1_58 (ec41470_3400_1g1_2137 p) (ec41470_3400_1g1_2485 p)

private theorem ec41470_3400_1g1_2503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_835) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_835 ec41470_3400_1g1_58 (ec41470_3400_1g1_2137 p) (ec41470_3400_1g1_2485 p)

private theorem ec41470_3400_1g1_2511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_611 ec41470_3400_1g1_1264 → @Eq Real ec41470_3400_1g1_611 ec41470_3400_1g1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1334 ec41470_3400_1g1_1264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p ec41470_3400_1g1_58 ec41470_3400_1g1_611 ec41470_3400_1g1_1334 ec41470_3400_1g1_1264 (ec41470_3400_1g1_2499 p)

private theorem ec41470_3400_1g1_2517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_833 (ec41470_3400_1g1_2127 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_833 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2127 p) (ec41470_3400_1g1_2501 p)

private theorem ec41470_3400_1g1_2519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_1184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_833) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_833 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2127 p) (ec41470_3400_1g1_2501 p)

private theorem ec41470_3400_1g1_2520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_1184 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_833) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_833 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2127 p) (ec41470_3400_1g1_2501 p)

private theorem ec41470_3400_1g1_2529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_563 p) ec41470_3400_1g1_1348 → @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_563 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1327 ec41470_3400_1g1_1348) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2191 p (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_563 p) ec41470_3400_1g1_1327 ec41470_3400_1g1_1348 (ec41470_3400_1g1_2520 p)

private theorem ec41470_3400_1g1_2536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_819) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_819 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2124 p) (ec41470_3400_1g1_2517 p)

private theorem ec41470_3400_1g1_2537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_149 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_819) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_819 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2124 p) (ec41470_3400_1g1_2517 p)

private theorem ec41470_3400_1g1_2538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_819 (ec41470_3400_1g1_2124 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_819 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2124 p) (ec41470_3400_1g1_2517 p)

private theorem ec41470_3400_1g1_2549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_3400_1g1_149 p)) (Nat.mul (nat_lit 3) ec41470_3400_1g1_1316) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2192 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1316 (nat_lit 3) (ec41470_3400_1g1_2536 p)

private theorem ec41470_3400_1g1_2550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec41470_3400_1g1_149 p))) (Nat.mul (nat_lit 300) ec41470_3400_1g1_1311) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1311 (nat_lit 300) (ec41470_3400_1g1_2537 p)

private theorem ec41470_3400_1g1_2554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_809) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_809 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2120 p) (ec41470_3400_1g1_2538 p)

private theorem ec41470_3400_1g1_2555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_809 (ec41470_3400_1g1_2120 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_809 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2120 p) (ec41470_3400_1g1_2538 p)

private theorem ec41470_3400_1g1_2558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_166 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_809) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_809 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2120 p) (ec41470_3400_1g1_2538 p)

private theorem ec41470_3400_1g1_2563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_1386 → @Eq Real (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_231 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1326 ec41470_3400_1g1_1386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_231 p) (ec41470_3400_1g1_464 p) ec41470_3400_1g1_1326 ec41470_3400_1g1_1386 (ec41470_3400_1g1_2550 p)

private theorem ec41470_3400_1g1_2569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_425 p) ec41470_3400_1g1_1365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_425 p)) (Nat.add ec41470_3400_1g1_1296 ec41470_3400_1g1_1365) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2195 p (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_425 p) ec41470_3400_1g1_1296 ec41470_3400_1g1_1365 (ec41470_3400_1g1_2558 p)

private theorem ec41470_3400_1g1_2574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_818 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_805) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_805 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2114 p) (ec41470_3400_1g1_2555 p)

private theorem ec41470_3400_1g1_2577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_805 (ec41470_3400_1g1_2114 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_805 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2114 p) (ec41470_3400_1g1_2555 p)

private theorem ec41470_3400_1g1_2578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_818 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_805) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_805 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2114 p) (ec41470_3400_1g1_2555 p)

private theorem ec41470_3400_1g1_2585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_166 p)) ec41470_3400_1g1_1303 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1290 ec41470_3400_1g1_1303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2203 p (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p) ec41470_3400_1g1_1290 ec41470_3400_1g1_1303 (ec41470_3400_1g1_2574 p)

private theorem ec41470_3400_1g1_2590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_883 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_791) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_791 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2103 p) (ec41470_3400_1g1_2577 p)

private theorem ec41470_3400_1g1_2591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_791 (ec41470_3400_1g1_2103 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_791 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2103 p) (ec41470_3400_1g1_2577 p)

private theorem ec41470_3400_1g1_2593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_883 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_791) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_791 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2103 p) (ec41470_3400_1g1_2577 p)

private theorem ec41470_3400_1g1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_231 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1326 ec41470_3400_1g1_1386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2563 p (ec41470_3400_1g1_2183 p ec41470_3400_1g1_898 (ec41470_3400_1g1_464 p) (ec41470_3400_1g1_2164 p) (ec41470_3400_1g1_2181 p))

private theorem ec41470_3400_1g1_2598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1326 ec41470_3400_1g1_1386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2596 p (ec41470_3400_1g1_362 p)

private theorem ec41470_3400_1g1_2606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_162 p) ec41470_3400_1g1_1154 → @Eq Real (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1282 ec41470_3400_1g1_1154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_162 p) ec41470_3400_1g1_1282 ec41470_3400_1g1_1154 (ec41470_3400_1g1_2593 p)

private theorem ec41470_3400_1g1_2611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 42331197669375999999)) ec41470_3400_1g1_1730) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1730 Bool.false (nat_lit 42331197669375999999) (ec41470_3400_1g1_2598 p)

private theorem ec41470_3400_1g1_2614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_461 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_780) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_780 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2095 p) (ec41470_3400_1g1_2591 p)

private theorem ec41470_3400_1g1_2615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_780) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_780 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2095 p) (ec41470_3400_1g1_2591 p)

private theorem ec41470_3400_1g1_2617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_780 (ec41470_3400_1g1_2095 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_780 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2095 p) (ec41470_3400_1g1_2591 p)

private theorem ec41470_3400_1g1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_463 p) ec41470_3400_1g1_1018 → @Eq Real (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1272 ec41470_3400_1g1_1018) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) ec41470_3400_1g1_1272 ec41470_3400_1g1_1018 (ec41470_3400_1g1_2615 p)

private theorem ec41470_3400_1g1_2631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_771) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_771 ec41470_3400_1g1_611 (ec41470_3400_1g1_2083 p) (ec41470_3400_1g1_2617 p)

private theorem ec41470_3400_1g1_2632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_611) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_771) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_771 ec41470_3400_1g1_611 (ec41470_3400_1g1_2083 p) (ec41470_3400_1g1_2617 p)

private theorem ec41470_3400_1g1_2634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_771 (ec41470_3400_1g1_2083 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_771 ec41470_3400_1g1_611 (ec41470_3400_1g1_2083 p) (ec41470_3400_1g1_2617 p)

private theorem ec41470_3400_1g1_2640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1316 → @LE.le Real Real.instLE ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1265 ec41470_3400_1g1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2206 p ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1265 ec41470_3400_1g1_1316 (ec41470_3400_1g1_2632 p)

private theorem ec41470_3400_1g1_2643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_762 (ec41470_3400_1g1_2076 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_762 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2076 p) (ec41470_3400_1g1_2634 p)

private theorem ec41470_3400_1g1_2644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_743 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_762) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_762 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2076 p) (ec41470_3400_1g1_2634 p)

private theorem ec41470_3400_1g1_2646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_743 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_762) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_762 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2076 p) (ec41470_3400_1g1_2634 p)

private theorem ec41470_3400_1g1_2651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_425 p)) (Nat.add ec41470_3400_1g1_1296 ec41470_3400_1g1_1365) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2569 p (ec41470_3400_1g1_2433 p)

private theorem ec41470_3400_1g1_2654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_563 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1327 ec41470_3400_1g1_1348) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2529 p (ec41470_3400_1g1_2486 p)

private theorem ec41470_3400_1g1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1286 → @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1248 ec41470_3400_1g1_1286) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_818 p) ec41470_3400_1g1_1248 ec41470_3400_1g1_1286 (ec41470_3400_1g1_2644 p)

private theorem ec41470_3400_1g1_2662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_736) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_736 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2070 p) (ec41470_3400_1g1_2643 p)

private theorem ec41470_3400_1g1_2663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_736 (ec41470_3400_1g1_2070 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_736 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2070 p) (ec41470_3400_1g1_2643 p)

private theorem ec41470_3400_1g1_2667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_63 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_736) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_736 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2070 p) (ec41470_3400_1g1_2643 p)

private theorem ec41470_3400_1g1_2674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_3400_1g1_63 p))) (Nat.mul (nat_lit 995) ec41470_3400_1g1_1244) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1244 (nat_lit 995) (ec41470_3400_1g1_2667 p)

private theorem ec41470_3400_1g1_2676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 610) (ec41470_3400_1g1_63 p)) (Nat.mul (nat_lit 610) ec41470_3400_1g1_1240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2192 p (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1240 (nat_lit 610) (ec41470_3400_1g1_2662 p)

private theorem ec41470_3400_1g1_2680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_714) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_714 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2056 p) (ec41470_3400_1g1_2663 p)

private theorem ec41470_3400_1g1_2683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_714 (ec41470_3400_1g1_2056 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_714 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2056 p) (ec41470_3400_1g1_2663 p)

private theorem ec41470_3400_1g1_2684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_434 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_714) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_714 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2056 p) (ec41470_3400_1g1_2663 p)

private theorem ec41470_3400_1g1_2692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1156 → @Eq Real (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_121 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1255 ec41470_3400_1g1_1156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_121 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1255 ec41470_3400_1g1_1156 (ec41470_3400_1g1_2674 p)

private theorem ec41470_3400_1g1_2696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_177 ec41470_3400_1g1_935 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1235 ec41470_3400_1g1_935) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2195 p (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177 ec41470_3400_1g1_1235 ec41470_3400_1g1_935 (ec41470_3400_1g1_2680 p)

private theorem ec41470_3400_1g1_2698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_473 p) ec41470_3400_1g1_1223 → @Eq Real (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1231 ec41470_3400_1g1_1223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_473 p) ec41470_3400_1g1_1231 ec41470_3400_1g1_1223 (ec41470_3400_1g1_2684 p)

private theorem ec41470_3400_1g1_2701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_473 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_705) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_705 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2047 p) (ec41470_3400_1g1_2683 p)

private theorem ec41470_3400_1g1_2702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_705 (ec41470_3400_1g1_2047 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_705 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2047 p) (ec41470_3400_1g1_2683 p)

private theorem ec41470_3400_1g1_2704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_473 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_705) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_705 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2047 p) (ec41470_3400_1g1_2683 p)

private theorem ec41470_3400_1g1_2716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1240 → @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1227 ec41470_3400_1g1_1240) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2206 p (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1227 ec41470_3400_1g1_1240 (ec41470_3400_1g1_2701 p)

private theorem ec41470_3400_1g1_2717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_693) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_693 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2038 p) (ec41470_3400_1g1_2702 p)

private theorem ec41470_3400_1g1_2720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_693 (ec41470_3400_1g1_2038 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_693 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2038 p) (ec41470_3400_1g1_2702 p)

private theorem ec41470_3400_1g1_2722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_693) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_693 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2038 p) (ec41470_3400_1g1_2702 p)

private theorem ec41470_3400_1g1_2736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_177 ec41470_3400_1g1_935 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_432 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1217 ec41470_3400_1g1_935) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2195 p (ec41470_3400_1g1_432 p) ec41470_3400_1g1_177 ec41470_3400_1g1_1217 ec41470_3400_1g1_935 (ec41470_3400_1g1_2722 p)

private theorem ec41470_3400_1g1_2737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_480 p) ec41470_3400_1g1_1210 → @Eq Real (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1220 ec41470_3400_1g1_1210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_480 p) ec41470_3400_1g1_1220 ec41470_3400_1g1_1210 (ec41470_3400_1g1_2717 p)

private theorem ec41470_3400_1g1_2740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_480 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_679 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2027 p) (ec41470_3400_1g1_2720 p)

private theorem ec41470_3400_1g1_2742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_679 (ec41470_3400_1g1_2027 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_679 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2027 p) (ec41470_3400_1g1_2720 p)

private theorem ec41470_3400_1g1_2743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_679 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2027 p) (ec41470_3400_1g1_2720 p)

private theorem ec41470_3400_1g1_2757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_971 → @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1209 ec41470_3400_1g1_971) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2206 p (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) ec41470_3400_1g1_1209 ec41470_3400_1g1_971 (ec41470_3400_1g1_2740 p)

private theorem ec41470_3400_1g1_2760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_665 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2022 p) (ec41470_3400_1g1_2742 p)

private theorem ec41470_3400_1g1_2761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_665 (ec41470_3400_1g1_2022 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_665 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2022 p) (ec41470_3400_1g1_2742 p)

private theorem ec41470_3400_1g1_2763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_665) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_665 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2022 p) (ec41470_3400_1g1_2742 p)

private theorem ec41470_3400_1g1_2774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_99 p))) ec41470_3400_1g1_1203 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2202 p (ec41470_3400_1g1_99 p) ec41470_3400_1g1_1203 (ec41470_3400_1g1_2760 p)

private theorem ec41470_3400_1g1_2777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1316 → @Eq Real (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1195 ec41470_3400_1g1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1195 ec41470_3400_1g1_1316 (ec41470_3400_1g1_2763 p)

private theorem ec41470_3400_1g1_2778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_653) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_653 ec41470_3400_1g1_67 (ec41470_3400_1g1_2014 p) (ec41470_3400_1g1_2761 p)

private theorem ec41470_3400_1g1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_653 (ec41470_3400_1g1_2014 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_653 ec41470_3400_1g1_67 (ec41470_3400_1g1_2014 p) (ec41470_3400_1g1_2761 p)

private theorem ec41470_3400_1g1_2781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_653) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_653 ec41470_3400_1g1_67 (ec41470_3400_1g1_2014 p) (ec41470_3400_1g1_2761 p)

private theorem ec41470_3400_1g1_2787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 610) (ec41470_3400_1g1_63 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1370 ec41470_3400_1g1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2451 p (ec41470_3400_1g1_2676 p)

private theorem ec41470_3400_1g1_2789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1370 ec41470_3400_1g1_1249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2787 p (ec41470_3400_1g1_299 p).2.1

private theorem ec41470_3400_1g1_2792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_180 p) ec41470_3400_1g1_1166 → @Eq Real (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1203 ec41470_3400_1g1_1166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_138 p) (ec41470_3400_1g1_180 p) ec41470_3400_1g1_1203 ec41470_3400_1g1_1166 (ec41470_3400_1g1_2774 p)

private theorem ec41470_3400_1g1_2798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_120 ec41470_3400_1g1_1095 → @Eq Real ec41470_3400_1g1_67 ec41470_3400_1g1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1186 ec41470_3400_1g1_1095) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p ec41470_3400_1g1_67 ec41470_3400_1g1_120 ec41470_3400_1g1_1186 ec41470_3400_1g1_1095 (ec41470_3400_1g1_2781 p)

private theorem ec41470_3400_1g1_2802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_648 (ec41470_3400_1g1_2008 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_648 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2008 p) (ec41470_3400_1g1_2780 p)

private theorem ec41470_3400_1g1_2805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_648) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_648 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2008 p) (ec41470_3400_1g1_2780 p)

private theorem ec41470_3400_1g1_2807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_173 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_648) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_648 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2008 p) (ec41470_3400_1g1_2780 p)

private theorem ec41470_3400_1g1_2813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1688) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1688 Bool.false (nat_lit 2559) (ec41470_3400_1g1_2789 p)

private theorem ec41470_3400_1g1_2814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_563 p) (ec41470_3400_1g1_178 p (ec41470_3400_1g1_425 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1352 ec41470_3400_1g1_1712) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2494 p (ec41470_3400_1g1_2651 p)

private theorem ec41470_3400_1g1_2818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1352 ec41470_3400_1g1_1712) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2814 p ((ec41470_3400_1g1_488 p).2.2.2.2.2.2.2.2.2.2.1 ((ec41470_3400_1g1_488 p).1 (ec41470_3400_1g1_1343 p) ((ec41470_3400_1g1_299 p).1 (ec41470_3400_1g1_720 p))))

private theorem ec41470_3400_1g1_2821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_611 ec41470_3400_1g1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1334 ec41470_3400_1g1_1264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2511 p (ec41470_3400_1g1_2631 p)

private theorem ec41470_3400_1g1_2823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1334 ec41470_3400_1g1_1264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2821 p ec41470_3400_1g1_823

private theorem ec41470_3400_1g1_2828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_67 ec41470_3400_1g1_1188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1182 ec41470_3400_1g1_1188) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2195 p (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67 ec41470_3400_1g1_1182 ec41470_3400_1g1_1188 (ec41470_3400_1g1_2807 p)

private theorem ec41470_3400_1g1_2831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_461 p) ec41470_3400_1g1_1275 → @Eq Real (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1180 ec41470_3400_1g1_1275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) ec41470_3400_1g1_1180 ec41470_3400_1g1_1275 (ec41470_3400_1g1_2805 p)

private theorem ec41470_3400_1g1_2834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_166 p))) (Nat.add ec41470_3400_1g1_1290 ec41470_3400_1g1_1303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2585 p (ec41470_3400_1g1_2554 p)

private theorem ec41470_3400_1g1_2836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_616 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_1996 p) (ec41470_3400_1g1_2802 p)

private theorem ec41470_3400_1g1_2837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_616) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_616 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_1996 p) (ec41470_3400_1g1_2802 p)

private theorem ec41470_3400_1g1_2838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_616 (ec41470_3400_1g1_1996 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_616 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_1996 p) (ec41470_3400_1g1_2802 p)

private theorem ec41470_3400_1g1_2847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1890) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1890 Bool.false (nat_lit 2559) (ec41470_3400_1g1_2818 p)

private theorem ec41470_3400_1g1_2849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 12699359300812799989759)) ec41470_3400_1g1_1685) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1685 Bool.false (nat_lit 12699359300812799989759) (ec41470_3400_1g1_2823 p)

private theorem ec41470_3400_1g1_2852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_428 p) ec41470_3400_1g1_1106 → @Eq Real (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1171 ec41470_3400_1g1_1106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_428 p) ec41470_3400_1g1_1171 ec41470_3400_1g1_1106 (ec41470_3400_1g1_2837 p)

private theorem ec41470_3400_1g1_2857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1278 → @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1683 ec41470_3400_1g1_1278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_859 p) (ec41470_3400_1g1_883 p) ec41470_3400_1g1_1683 ec41470_3400_1g1_1278 (ec41470_3400_1g1_2834 p)

private theorem ec41470_3400_1g1_2860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_596 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_1984 p) (ec41470_3400_1g1_2838 p)

private theorem ec41470_3400_1g1_2863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_596 (ec41470_3400_1g1_1984 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_596 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_1984 p) (ec41470_3400_1g1_2838 p)

private theorem ec41470_3400_1g1_2864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_596 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_1984 p) (ec41470_3400_1g1_2838 p)

private theorem ec41470_3400_1g1_2871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1794 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1892 ec41470_3400_1g1_1794) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1892 ec41470_3400_1g1_1794 Bool.false Bool.false (ec41470_3400_1g1_2847 p)

private theorem ec41470_3400_1g1_2874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1956 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1687 ec41470_3400_1g1_1956) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1687 ec41470_3400_1g1_1956 Bool.false Bool.false (ec41470_3400_1g1_2849 p)

private theorem ec41470_3400_1g1_2880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_583 (ec41470_3400_1g1_1975 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_583 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_1975 p) (ec41470_3400_1g1_2863 p)

private theorem ec41470_3400_1g1_2881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_162 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_583 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_1975 p) (ec41470_3400_1g1_2863 p)

private theorem ec41470_3400_1g1_2884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_583 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_1975 p) (ec41470_3400_1g1_2863 p)

private theorem ec41470_3400_1g1_2886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_3400_1g1_611 (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1265 ec41470_3400_1g1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2640 p (ec41470_3400_1g1_2536 p)

private theorem ec41470_3400_1g1_2891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1265 ec41470_3400_1g1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2886 p (ec41470_3400_1g1_2091 p)

private theorem ec41470_3400_1g1_2893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_417 p)) ec41470_3400_1g1_1162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1153 ec41470_3400_1g1_1162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2203 p (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1153 ec41470_3400_1g1_1162 (ec41470_3400_1g1_2881 p)

private theorem ec41470_3400_1g1_2897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_575 (ec41470_3400_1g1_1957 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_575 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_1957 p) (ec41470_3400_1g1_2880 p)

private theorem ec41470_3400_1g1_2898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_575 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_1957 p) (ec41470_3400_1g1_2880 p)

private theorem ec41470_3400_1g1_2900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_575 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_1957 p) (ec41470_3400_1g1_2880 p)

private theorem ec41470_3400_1g1_2905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 12699359300812799989759)) ec41470_3400_1g1_1670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1670 Bool.false (nat_lit 12699359300812799989759) (ec41470_3400_1g1_2891 p)

private theorem ec41470_3400_1g1_2911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_467 p))) ec41470_3400_1g1_1139 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2202 p (ec41470_3400_1g1_467 p) ec41470_3400_1g1_1139 (ec41470_3400_1g1_2900 p)

private theorem ec41470_3400_1g1_2913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_214 p) ec41470_3400_1g1_1321 → @Eq Real (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1138 ec41470_3400_1g1_1321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) ec41470_3400_1g1_1138 ec41470_3400_1g1_1321 (ec41470_3400_1g1_2898 p)

private theorem ec41470_3400_1g1_2914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_545) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_545 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1944 p) (ec41470_3400_1g1_2897 p)

private theorem ec41470_3400_1g1_2915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_545 (ec41470_3400_1g1_1944 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_545 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1944 p) (ec41470_3400_1g1_2897 p)

private theorem ec41470_3400_1g1_2917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_578 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_545) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_545 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1944 p) (ec41470_3400_1g1_2897 p)

private theorem ec41470_3400_1g1_2927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1508 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1680 ec41470_3400_1g1_1508) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1680 ec41470_3400_1g1_1508 Bool.false Bool.false (ec41470_3400_1g1_2905 p)

private theorem ec41470_3400_1g1_2929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1069 → @Eq Real (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_469 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1139 ec41470_3400_1g1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_469 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1139 ec41470_3400_1g1_1069 (ec41470_3400_1g1_2911 p)

private theorem ec41470_3400_1g1_2932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p))) ec41470_3400_1g1_1125 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2202 p (ec41470_3400_1g1_578 p) ec41470_3400_1g1_1125 (ec41470_3400_1g1_2917 p)

private theorem ec41470_3400_1g1_2933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1558 → @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1131 ec41470_3400_1g1_1558) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) ec41470_3400_1g1_1131 ec41470_3400_1g1_1558 (ec41470_3400_1g1_2914 p)

private theorem ec41470_3400_1g1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_576 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_526) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_526 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1926 p) (ec41470_3400_1g1_2915 p)

private theorem ec41470_3400_1g1_2939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_526) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_526 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1926 p) (ec41470_3400_1g1_2915 p)

private theorem ec41470_3400_1g1_2941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_526 (ec41470_3400_1g1_1926 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_526 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1926 p) (ec41470_3400_1g1_2915 p)

private theorem ec41470_3400_1g1_2950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1046 → @Eq Real (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_586 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1125 ec41470_3400_1g1_1046) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_586 p) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1125 ec41470_3400_1g1_1046 (ec41470_3400_1g1_2932 p)

private theorem ec41470_3400_1g1_2954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_428 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_500 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1906 p) (ec41470_3400_1g1_2941 p)

private theorem ec41470_3400_1g1_2957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_428 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_500 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1906 p) (ec41470_3400_1g1_2941 p)

private theorem ec41470_3400_1g1_2958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_500 (ec41470_3400_1g1_1906 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_500 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1906 p) (ec41470_3400_1g1_2941 p)

private theorem ec41470_3400_1g1_2967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_743 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1248 ec41470_3400_1g1_1286) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2657 p (ec41470_3400_1g1_2578 p)

private theorem ec41470_3400_1g1_2971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1248 ec41470_3400_1g1_1286) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2967 p (ec41470_3400_1g1_2098 p)

private theorem ec41470_3400_1g1_2974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_576 p)) ec41470_3400_1g1_1112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_576 p))) (Nat.add ec41470_3400_1g1_1110 ec41470_3400_1g1_1112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2203 p (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1110 ec41470_3400_1g1_1112 (ec41470_3400_1g1_2957 p)

private theorem ec41470_3400_1g1_2976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_471 ec41470_3400_1g1_65 (ec41470_3400_1g1_1895 p) (ec41470_3400_1g1_2958 p)

private theorem ec41470_3400_1g1_2979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_471 ec41470_3400_1g1_65 (ec41470_3400_1g1_1895 p) (ec41470_3400_1g1_2958 p)

private theorem ec41470_3400_1g1_2981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_471 (ec41470_3400_1g1_1895 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_471 ec41470_3400_1g1_65 (ec41470_3400_1g1_1895 p) (ec41470_3400_1g1_2958 p)

private theorem ec41470_3400_1g1_2992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1656) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1656 Bool.false (nat_lit 2559) (ec41470_3400_1g1_2971 p)

private theorem ec41470_3400_1g1_2998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1g1_65)) (Nat.mul (nat_lit 10) ec41470_3400_1g1_1086) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p ec41470_3400_1g1_65 ec41470_3400_1g1_1086 (nat_lit 10) (ec41470_3400_1g1_2979 p)

private theorem ec41470_3400_1g1_2999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_65) (Nat.mul (nat_lit 256) ec41470_3400_1g1_1085) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2192 p ec41470_3400_1g1_65 ec41470_3400_1g1_1085 (nat_lit 256) (ec41470_3400_1g1_2976 p)

private theorem ec41470_3400_1g1_3002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_445) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_445 ec41470_3400_1g1_61 (ec41470_3400_1g1_1870 p) (ec41470_3400_1g1_2981 p)

private theorem ec41470_3400_1g1_3004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_445 (ec41470_3400_1g1_1870 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_445 ec41470_3400_1g1_61 (ec41470_3400_1g1_1870 p) (ec41470_3400_1g1_2981 p)

private theorem ec41470_3400_1g1_3005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_445) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_445 ec41470_3400_1g1_61 (ec41470_3400_1g1_1870 p) (ec41470_3400_1g1_2981 p)

private theorem ec41470_3400_1g1_3018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_54 ec41470_3400_1g1_1371 → @Eq Real ec41470_3400_1g1_54 ec41470_3400_1g1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1108 ec41470_3400_1g1_1371) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p ec41470_3400_1g1_116 ec41470_3400_1g1_54 ec41470_3400_1g1_1108 ec41470_3400_1g1_1371 (ec41470_3400_1g1_2998 p)

private theorem ec41470_3400_1g1_3021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec41470_3400_1g1_61) (Nat.mul (nat_lit 3) ec41470_3400_1g1_1077) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2211 p (nat_lit 3) (ec41470_3400_1g1_3002 p)

private theorem ec41470_3400_1g1_3022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3400_1g1_61) (Nat.mul (nat_lit 1) ec41470_3400_1g1_1077) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2211 p (nat_lit 1) (ec41470_3400_1g1_3002 p)

private theorem ec41470_3400_1g1_3023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3400_1g1_61)) (Nat.mul (nat_lit 10) ec41470_3400_1g1_1074) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p ec41470_3400_1g1_61 ec41470_3400_1g1_1074 (nat_lit 10) (ec41470_3400_1g1_3005 p)

private theorem ec41470_3400_1g1_3028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_418 (ec41470_3400_1g1_1843 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_418 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1843 p) (ec41470_3400_1g1_3004 p)

private theorem ec41470_3400_1g1_3029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_418) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_418 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1843 p) (ec41470_3400_1g1_3004 p)

private theorem ec41470_3400_1g1_3033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_504 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_418) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_418 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1843 p) (ec41470_3400_1g1_3004 p)

private theorem ec41470_3400_1g1_3046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_57 ec41470_3400_1g1_957 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1088 ec41470_3400_1g1_957) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2195 p ec41470_3400_1g1_129 ec41470_3400_1g1_57 ec41470_3400_1g1_1088 ec41470_3400_1g1_957 (ec41470_3400_1g1_3022 p)

private theorem ec41470_3400_1g1_3049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_54) ec41470_3400_1g1_1380 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_139 ec41470_3400_1g1_54)) (Nat.add ec41470_3400_1g1_1097 ec41470_3400_1g1_1380) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2203 p ec41470_3400_1g1_139 ec41470_3400_1g1_54 ec41470_3400_1g1_1097 ec41470_3400_1g1_1380 (ec41470_3400_1g1_3023 p)

private theorem ec41470_3400_1g1_3051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_388 (ec41470_3400_1g1_1762 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_388 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1762 p) (ec41470_3400_1g1_3028 p)

private theorem ec41470_3400_1g1_3054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_607 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_388 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1762 p) (ec41470_3400_1g1_3028 p)

private theorem ec41470_3400_1g1_3055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_607 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_388 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1762 p) (ec41470_3400_1g1_3028 p)

private theorem ec41470_3400_1g1_3061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1195 ec41470_3400_1g1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2777 p (ec41470_3400_1g1_2536 p)

private theorem ec41470_3400_1g1_3063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1195 ec41470_3400_1g1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3061 p (ec41470_3400_1g1_359 p)

private theorem ec41470_3400_1g1_3069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_764 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_372 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1593 p) (ec41470_3400_1g1_3051 p)

private theorem ec41470_3400_1g1_3071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_372 (ec41470_3400_1g1_1593 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_372 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1593 p) (ec41470_3400_1g1_3051 p)

private theorem ec41470_3400_1g1_3073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_764 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_372) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_372 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1593 p) (ec41470_3400_1g1_3051 p)

private theorem ec41470_3400_1g1_3080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1640) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1640 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3063 p)

private theorem ec41470_3400_1g1_3083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_1025 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_336) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_336 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1314 p) (ec41470_3400_1g1_3071 p)

private theorem ec41470_3400_1g1_3085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_336 (ec41470_3400_1g1_1314 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_336 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1314 p) (ec41470_3400_1g1_3071 p)

private theorem ec41470_3400_1g1_3086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_1025 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_336) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_336 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1314 p) (ec41470_3400_1g1_3071 p)

private theorem ec41470_3400_1g1_3090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_607 p)) ec41470_3400_1g1_1055 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_607 p))) (Nat.add ec41470_3400_1g1_1038 ec41470_3400_1g1_1055) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2203 p (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1038 ec41470_3400_1g1_1055 (ec41470_3400_1g1_3073 p)

private theorem ec41470_3400_1g1_3097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_463 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_316) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_316 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1121 p) (ec41470_3400_1g1_3085 p)

private theorem ec41470_3400_1g1_3098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_316 (ec41470_3400_1g1_1121 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_316 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1121 p) (ec41470_3400_1g1_3085 p)

private theorem ec41470_3400_1g1_3099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_463 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_316) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_316 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1121 p) (ec41470_3400_1g1_3085 p)

private theorem ec41470_3400_1g1_3104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_60) ec41470_3400_1g1_1357 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_60)) (Nat.add ec41470_3400_1g1_1032 ec41470_3400_1g1_1357) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2203 p (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_60 ec41470_3400_1g1_1032 ec41470_3400_1g1_1357 (ec41470_3400_1g1_3083 p)

private theorem ec41470_3400_1g1_3110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_54 ec41470_3400_1g1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1108 ec41470_3400_1g1_1371) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3018 p (ec41470_3400_1g1_2376 p)

private theorem ec41470_3400_1g1_3112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1108 ec41470_3400_1g1_1371) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3110 p ec41470_3400_1g1_179

private theorem ec41470_3400_1g1_3119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_267 (ec41470_3400_1g1_894 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_267 ec41470_3400_1g1_420 (ec41470_3400_1g1_894 p) (ec41470_3400_1g1_3098 p)

private theorem ec41470_3400_1g1_3120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_267) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_267 ec41470_3400_1g1_420 (ec41470_3400_1g1_894 p) (ec41470_3400_1g1_3098 p)

private theorem ec41470_3400_1g1_3122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_267) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_267 ec41470_3400_1g1_420 (ec41470_3400_1g1_894 p) (ec41470_3400_1g1_3098 p)

private theorem ec41470_3400_1g1_3124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_504 p)) ec41470_3400_1g1_1067 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1016 ec41470_3400_1g1_1067) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2203 p (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1016 ec41470_3400_1g1_1067 (ec41470_3400_1g1_3097 p)

private theorem ec41470_3400_1g1_3128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 12699359300812799989759)) ec41470_3400_1g1_1626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1626 Bool.false (nat_lit 12699359300812799989759) (ec41470_3400_1g1_3112 p)

private theorem ec41470_3400_1g1_3130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_139 ec41470_3400_1g1_54)) (Nat.add ec41470_3400_1g1_1097 ec41470_3400_1g1_1380) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3049 p (ec41470_3400_1g1_2372 p)

private theorem ec41470_3400_1g1_3138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_220 (ec41470_3400_1g1_798 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_220 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_798 p) (ec41470_3400_1g1_3119 p)

private theorem ec41470_3400_1g1_3139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_220 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_798 p) (ec41470_3400_1g1_3119 p)

private theorem ec41470_3400_1g1_3141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_161 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_220 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_798 p) (ec41470_3400_1g1_3119 p)

private theorem ec41470_3400_1g1_3144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3400_1g1_420) (Nat.mul (nat_lit 100) ec41470_3400_1g1_984) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2214 p (nat_lit 100) (ec41470_3400_1g1_3122 p)

private theorem ec41470_3400_1g1_3146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec41470_3400_1g1_420) (Nat.mul (nat_lit 406) ec41470_3400_1g1_984) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2214 p (nat_lit 406) (ec41470_3400_1g1_3122 p)

private theorem ec41470_3400_1g1_3148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_3400_1g1_420)) (Nat.mul (nat_lit 594) ec41470_3400_1g1_1000) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p ec41470_3400_1g1_420 ec41470_3400_1g1_1000 (nat_lit 594) (ec41470_3400_1g1_3120 p)

private theorem ec41470_3400_1g1_3150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_61 ec41470_3400_1g1_1077 → @Eq Real ec41470_3400_1g1_61 ec41470_3400_1g1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1000 ec41470_3400_1g1_1077) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p ec41470_3400_1g1_420 ec41470_3400_1g1_61 ec41470_3400_1g1_1000 ec41470_3400_1g1_1077 (ec41470_3400_1g1_3120 p)

private theorem ec41470_3400_1g1_3156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1657 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1634 ec41470_3400_1g1_1657) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1634 ec41470_3400_1g1_1657 Bool.false Bool.false (ec41470_3400_1g1_3128 p)

private theorem ec41470_3400_1g1_3159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_58 ec41470_3400_1g1_1341 → @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1615 ec41470_3400_1g1_1341) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p ec41470_3400_1g1_258 ec41470_3400_1g1_58 ec41470_3400_1g1_1615 ec41470_3400_1g1_1341 (ec41470_3400_1g1_3130 p)

private theorem ec41470_3400_1g1_3163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_168 (ec41470_3400_1g1_706 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_168 ec41470_3400_1g1_57 (ec41470_3400_1g1_706 p) (ec41470_3400_1g1_3138 p)

private theorem ec41470_3400_1g1_3164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_168 ec41470_3400_1g1_57 (ec41470_3400_1g1_706 p) (ec41470_3400_1g1_3138 p)

private theorem ec41470_3400_1g1_3166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_168 ec41470_3400_1g1_57 (ec41470_3400_1g1_706 p) (ec41470_3400_1g1_3138 p)

private theorem ec41470_3400_1g1_3168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3400_1g1_161 p))) (Nat.mul (nat_lit 10000) ec41470_3400_1g1_972) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p (ec41470_3400_1g1_161 p) ec41470_3400_1g1_972 (nat_lit 10000) (ec41470_3400_1g1_3141 p)

private theorem ec41470_3400_1g1_3173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_128 ec41470_3400_1g1_1100 → @LE.le Real Real.instLE ec41470_3400_1g1_444 ec41470_3400_1g1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1017 ec41470_3400_1g1_1100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2206 p ec41470_3400_1g1_444 ec41470_3400_1g1_128 ec41470_3400_1g1_1017 ec41470_3400_1g1_1100 (ec41470_3400_1g1_3148 p)

private theorem ec41470_3400_1g1_3180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_70 ec41470_3400_1g1_415 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_70 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_415 (ec41470_3400_1g1_3163 p)

private theorem ec41470_3400_1g1_3182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_466 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_70 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_415 (ec41470_3400_1g1_3163 p)

private theorem ec41470_3400_1g1_3185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (ec41470_3400_1g1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_70 (ec41470_3400_1g1_466 p) ec41470_3400_1g1_415 (ec41470_3400_1g1_3163 p)

private theorem ec41470_3400_1g1_3187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3400_1g1_57)) (Nat.mul (nat_lit 256) ec41470_3400_1g1_950) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p ec41470_3400_1g1_57 ec41470_3400_1g1_950 (nat_lit 256) (ec41470_3400_1g1_3164 p)

private theorem ec41470_3400_1g1_3188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_466 p) ec41470_3400_1g1_932 → @Eq Real (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_210 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_989 ec41470_3400_1g1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_210 p) (ec41470_3400_1g1_466 p) ec41470_3400_1g1_989 ec41470_3400_1g1_932 (ec41470_3400_1g1_3168 p)

private theorem ec41470_3400_1g1_3197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1227 ec41470_3400_1g1_1240) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2716 p (ec41470_3400_1g1_2662 p)

private theorem ec41470_3400_1g1_3198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1227 ec41470_3400_1g1_1240) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3197 p (ec41470_3400_1g1_722 p)

private theorem ec41470_3400_1g1_3211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 ec41470_3400_1g1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p ec41470_3400_1g1_1 ec41470_3400_1g1_124 ec41470_3400_1g1_222 (ec41470_3400_1g1_3180 p)

private theorem ec41470_3400_1g1_3212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p) ec41470_3400_1g1_1 ec41470_3400_1g1_222 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2179 p ec41470_3400_1g1_1 ec41470_3400_1g1_124 ec41470_3400_1g1_222 (ec41470_3400_1g1_3180 p)

private theorem ec41470_3400_1g1_3213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 ec41470_3400_1g1_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p ec41470_3400_1g1_1 ec41470_3400_1g1_124 ec41470_3400_1g1_222 (ec41470_3400_1g1_3180 p)

private theorem ec41470_3400_1g1_3214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3400_1g1_466 p))) (Nat.mul (nat_lit 65536) ec41470_3400_1g1_931) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p (ec41470_3400_1g1_466 p) ec41470_3400_1g1_931 (nat_lit 65536) (ec41470_3400_1g1_3182 p)

private theorem ec41470_3400_1g1_3217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_443 ec41470_3400_1g1_1008 → @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_973 ec41470_3400_1g1_1008) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2206 p ec41470_3400_1g1_114 ec41470_3400_1g1_443 ec41470_3400_1g1_973 ec41470_3400_1g1_1008 (ec41470_3400_1g1_3187 p)

private theorem ec41470_3400_1g1_3226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 985599)) ec41470_3400_1g1_1618) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1618 Bool.false (nat_lit 985599) (ec41470_3400_1g1_3198 p)

private theorem ec41470_3400_1g1_3232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1231 ec41470_3400_1g1_1223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2698 p (ec41470_3400_1g1_2704 p)

private theorem ec41470_3400_1g1_3234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1231 ec41470_3400_1g1_1223) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3232 p (ec41470_3400_1g1_454 p)

private theorem ec41470_3400_1g1_3236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_904 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2177 p (nat_lit 1) ec41470_3400_1g1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4069718705985286480145332)) (ec41470_3400_1g1_3212 p)

private theorem ec41470_3400_1g1_3238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4069718705985286480145332) ec41470_3400_1g1_904 (ec41470_3400_1g1_2172 p)) ec41470_3400_1g1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_904 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2183 p (nat_lit 1) ec41470_3400_1g1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4069718705985286480145332)) (ec41470_3400_1g1_3212 p)

private theorem ec41470_3400_1g1_3241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_3400_1g1_124)) (Nat.mul (nat_lit 69) ec41470_3400_1g1_921) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2207 p ec41470_3400_1g1_124 ec41470_3400_1g1_921 (nat_lit 69) (ec41470_3400_1g1_3213 p)

private theorem ec41470_3400_1g1_3244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec41470_3400_1g1_124) (Nat.mul (nat_lit 1048576) ec41470_3400_1g1_922) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2192 p ec41470_3400_1g1_124 ec41470_3400_1g1_922 (nat_lit 1048576) (ec41470_3400_1g1_3211 p)

private theorem ec41470_3400_1g1_3246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_1507 → @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_949 ec41470_3400_1g1_1507) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2191 p (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) ec41470_3400_1g1_949 ec41470_3400_1g1_1507 (ec41470_3400_1g1_3214 p)

private theorem ec41470_3400_1g1_3250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1138 ec41470_3400_1g1_1321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2913 p (ec41470_3400_1g1_2549 p)

private theorem ec41470_3400_1g1_3251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1138 ec41470_3400_1g1_1321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3250 p (ec41470_3400_1g1_363 p)

private theorem ec41470_3400_1g1_3257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1683 ec41470_3400_1g1_1278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2857 p (ec41470_3400_1g1_2590 p)

private theorem ec41470_3400_1g1_3266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1180 ec41470_3400_1g1_1275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2831 p (ec41470_3400_1g1_2614 p)

private theorem ec41470_3400_1g1_3267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1180 ec41470_3400_1g1_1275) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3266 p (ec41470_3400_1g1_777 p)

private theorem ec41470_3400_1g1_3270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1834 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1630 ec41470_3400_1g1_1834) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1630 ec41470_3400_1g1_1834 Bool.false Bool.true (ec41470_3400_1g1_3226 p)

private theorem ec41470_3400_1g1_3280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add (nat_lit 0) ec41470_3400_1g1_922) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2191 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_922 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_2184 p)) (ec41470_3400_1g1_3211 p)

private theorem ec41470_3400_1g1_3281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_56)) ec41470_3400_1g1_913 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2202 p ec41470_3400_1g1_56 ec41470_3400_1g1_913 (ec41470_3400_1g1_3238 p)

private theorem ec41470_3400_1g1_3283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add (nat_lit 0) ec41470_3400_1g1_922) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3280 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3400_1g1_3286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 985599)) ec41470_3400_1g1_1610) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1610 Bool.false (nat_lit 985599) (ec41470_3400_1g1_3234 p)

private theorem ec41470_3400_1g1_3288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_286 ec41470_3400_1g1_1449 → @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_915 ec41470_3400_1g1_1449) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2198 p ec41470_3400_1g1_56 ec41470_3400_1g1_286 ec41470_3400_1g1_915 ec41470_3400_1g1_1449 (ec41470_3400_1g1_3236 p)

private theorem ec41470_3400_1g1_3289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_441 ec41470_3400_1g1_1021 → @LT.lt Real Real.instLT ec41470_3400_1g1_174 ec41470_3400_1g1_441 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_941 ec41470_3400_1g1_1021) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2191 p ec41470_3400_1g1_174 ec41470_3400_1g1_441 ec41470_3400_1g1_941 ec41470_3400_1g1_1021 (ec41470_3400_1g1_3241 p)

private theorem ec41470_3400_1g1_3293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1607) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1607 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3251 p)

private theorem ec41470_3400_1g1_3297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1683 ec41470_3400_1g1_1278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3257 p (ec41470_3400_1g1_2263 p)

private theorem ec41470_3400_1g1_3298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1602) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1602 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3267 p)

private theorem ec41470_3400_1g1_3310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 290267006692768507249932)) ec41470_3400_1g1_942) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_942 Bool.true (nat_lit 290267006692768507249932) (ec41470_3400_1g1_3283 p)

private theorem ec41470_3400_1g1_3313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_60 ec41470_3400_1g1_1362 → @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_913 ec41470_3400_1g1_1362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p ec41470_3400_1g1_88 ec41470_3400_1g1_60 ec41470_3400_1g1_913 ec41470_3400_1g1_1362 (ec41470_3400_1g1_3281 p)

private theorem ec41470_3400_1g1_3316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1624 ec41470_3400_1g1_1928) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1624 ec41470_3400_1g1_1928 Bool.false Bool.false (ec41470_3400_1g1_3286 p)

private theorem ec41470_3400_1g1_3318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_60)) (Nat.add ec41470_3400_1g1_1032 ec41470_3400_1g1_1357) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3104 p (ec41470_3400_1g1_2458 p)

private theorem ec41470_3400_1g1_3320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1908 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1625 ec41470_3400_1g1_1908) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1625 ec41470_3400_1g1_1908 Bool.false Bool.false (ec41470_3400_1g1_3293 p)

private theorem ec41470_3400_1g1_3322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1868) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1868 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3297 p)

private theorem ec41470_3400_1g1_3323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1596 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1612 ec41470_3400_1g1_1596) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1612 ec41470_3400_1g1_1596 Bool.false Bool.false (ec41470_3400_1g1_3298 p)

private theorem ec41470_3400_1g1_3326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1282 ec41470_3400_1g1_1154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2606 p (ec41470_3400_1g1_2884 p)

private theorem ec41470_3400_1g1_3328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1282 ec41470_3400_1g1_1154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3326 p (ec41470_3400_1g1_930 p)

private theorem ec41470_3400_1g1_3343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_1184 p) ec41470_3400_1g1_1325 → @Eq Real (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_1047 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1576 ec41470_3400_1g1_1325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_1047 p) (ec41470_3400_1g1_1184 p) ec41470_3400_1g1_1576 ec41470_3400_1g1_1325 (ec41470_3400_1g1_3318 p)

private theorem ec41470_3400_1g1_3344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1590) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1590 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3328 p)

private theorem ec41470_3400_1g1_3357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1995 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1872 ec41470_3400_1g1_1995) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1872 ec41470_3400_1g1_1995 Bool.false Bool.false (ec41470_3400_1g1_3322 p)

private theorem ec41470_3400_1g1_3365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1643 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1599 ec41470_3400_1g1_1643) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1599 ec41470_3400_1g1_1643 Bool.false Bool.false (ec41470_3400_1g1_3344 p)

private theorem ec41470_3400_1g1_3373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1220 ec41470_3400_1g1_1210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2737 p (ec41470_3400_1g1_2743 p)

private theorem ec41470_3400_1g1_3375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1220 ec41470_3400_1g1_1210) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3373 p (ec41470_3400_1g1_455 p)

private theorem ec41470_3400_1g1_3388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 645922815999999)) ec41470_3400_1g1_1584) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1584 Bool.false (nat_lit 645922815999999) (ec41470_3400_1g1_3375 p)

private theorem ec41470_3400_1g1_3417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_58 ec41470_3400_1g1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1615 ec41470_3400_1g1_1341) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3159 p (ec41470_3400_1g1_2503 p)

private theorem ec41470_3400_1g1_3419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1615 ec41470_3400_1g1_1341) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3417 p ec41470_3400_1g1_290

private theorem ec41470_3400_1g1_3420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_121 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1255 ec41470_3400_1g1_1156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2692 p (ec41470_3400_1g1_2864 p)

private theorem ec41470_3400_1g1_3422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1255 ec41470_3400_1g1_1156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3420 p (ec41470_3400_1g1_332 p)

private theorem ec41470_3400_1g1_3436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1580) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1580 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3422 p)

private theorem ec41470_3400_1g1_3437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 12699359300812799989759)) ec41470_3400_1g1_1857) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1857 Bool.false (nat_lit 12699359300812799989759) (ec41470_3400_1g1_3419 p)

private theorem ec41470_3400_1g1_3447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_60 ec41470_3400_1g1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_913 ec41470_3400_1g1_1362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3313 p (ec41470_3400_1g1_2457 p)

private theorem ec41470_3400_1g1_3450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_913 ec41470_3400_1g1_1362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3447 p ec41470_3400_1g1_36

private theorem ec41470_3400_1g1_3458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1862 ec41470_3400_1g1_1553) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1862 ec41470_3400_1g1_1553 Bool.false Bool.false (ec41470_3400_1g1_3437 p)

private theorem ec41470_3400_1g1_3465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1549) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1549 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3450 p)

private theorem ec41470_3400_1g1_3477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_173 p) ec41470_3400_1g1_67) (Nat.add ec41470_3400_1g1_1182 ec41470_3400_1g1_1188) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2828 p (ec41470_3400_1g1_2778 p)

private theorem ec41470_3400_1g1_3479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1203 ec41470_3400_1g1_1166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2792 p (ec41470_3400_1g1_2836 p)

private theorem ec41470_3400_1g1_3481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1203 ec41470_3400_1g1_1166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3479 p (ec41470_3400_1g1_113 p)

private theorem ec41470_3400_1g1_3489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1557) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1557 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3481 p)

private theorem ec41470_3400_1g1_3498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1566 ec41470_3400_1g1_1587) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1566 ec41470_3400_1g1_1587 Bool.false Bool.false (ec41470_3400_1g1_3489 p)

private theorem ec41470_3400_1g1_3502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1272 ec41470_3400_1g1_1018) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2625 p (ec41470_3400_1g1_3099 p)

private theorem ec41470_3400_1g1_3505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1272 ec41470_3400_1g1_1018) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3502 p (ec41470_3400_1g1_721 p)

private theorem ec41470_3400_1g1_3510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_1047 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1576 ec41470_3400_1g1_1325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3343 p (ec41470_3400_1g1_2519 p)

private theorem ec41470_3400_1g1_3512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1539) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1539 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3505 p)

private theorem ec41470_3400_1g1_3519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1545 ec41470_3400_1g1_1738) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1545 ec41470_3400_1g1_1738 Bool.false Bool.false (ec41470_3400_1g1_3512 p)

private theorem ec41470_3400_1g1_3524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1576 ec41470_3400_1g1_1325) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3510 p (ec41470_3400_1g1_2296 p)

private theorem ec41470_3400_1g1_3528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_417 p))) (Nat.add ec41470_3400_1g1_1153 ec41470_3400_1g1_1162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2893 p (ec41470_3400_1g1_2860 p)

private theorem ec41470_3400_1g1_3532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1850) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1850 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3524 p)

private theorem ec41470_3400_1g1_3538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1118 → @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1534 ec41470_3400_1g1_1118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_519 p) (ec41470_3400_1g1_576 p) ec41470_3400_1g1_1534 ec41470_3400_1g1_1118 (ec41470_3400_1g1_3528 p)

private theorem ec41470_3400_1g1_3552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1171 ec41470_3400_1g1_1106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2852 p (ec41470_3400_1g1_2954 p)

private theorem ec41470_3400_1g1_3553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1171 ec41470_3400_1g1_1106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3552 p (ec41470_3400_1g1_840 p)

private theorem ec41470_3400_1g1_3559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_67 ec41470_3400_1g1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1186 ec41470_3400_1g1_1095) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2798 p (ec41470_3400_1g1_3021 p)

private theorem ec41470_3400_1g1_3561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1186 ec41470_3400_1g1_1095) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3559 p ec41470_3400_1g1_189

private theorem ec41470_3400_1g1_3563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1514) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1514 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3553 p)

private theorem ec41470_3400_1g1_3565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1518) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1518 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3561 p)

private theorem ec41470_3400_1g1_3567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1661 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1528 ec41470_3400_1g1_1661) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1528 ec41470_3400_1g1_1661 Bool.false Bool.false (ec41470_3400_1g1_3565 p)

private theorem ec41470_3400_1g1_3573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_434 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1235 ec41470_3400_1g1_935) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2696 p (ec41470_3400_1g1_3244 p)

private theorem ec41470_3400_1g1_3576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_161 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1209 ec41470_3400_1g1_971) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2757 p (ec41470_3400_1g1_3139 p)

private theorem ec41470_3400_1g1_3577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1209 ec41470_3400_1g1_971) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3576 p (ec41470_3400_1g1_747 p)

private theorem ec41470_3400_1g1_3582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 645922815999999)) ec41470_3400_1g1_1497) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1497 Bool.false (nat_lit 645922815999999) (ec41470_3400_1g1_3577 p)

private theorem ec41470_3400_1g1_3583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_576 p))) (Nat.add ec41470_3400_1g1_1110 ec41470_3400_1g1_1112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2974 p (ec41470_3400_1g1_2938 p)

private theorem ec41470_3400_1g1_3587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_432 p) ec41470_3400_1g1_177) (Nat.add ec41470_3400_1g1_1217 ec41470_3400_1g1_935) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2736 p (ec41470_3400_1g1_3244 p)

private theorem ec41470_3400_1g1_3589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_764 p) ec41470_3400_1g1_1043 → @Eq Real (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1498 ec41470_3400_1g1_1043) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_726 p) (ec41470_3400_1g1_764 p) ec41470_3400_1g1_1498 ec41470_3400_1g1_1043 (ec41470_3400_1g1_3583 p)

private theorem ec41470_3400_1g1_3593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_469 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1139 ec41470_3400_1g1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2929 p (ec41470_3400_1g1_3033 p)

private theorem ec41470_3400_1g1_3594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1139 ec41470_3400_1g1_1069) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3593 p (ec41470_3400_1g1_468 p)

private theorem ec41470_3400_1g1_3598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1494) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1494 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3594 p)

private theorem ec41470_3400_1g1_3605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1503 ec41470_3400_1g1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1503 ec41470_3400_1g1_1459 Bool.false Bool.false (ec41470_3400_1g1_3598 p)

private theorem ec41470_3400_1g1_3607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_586 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1125 ec41470_3400_1g1_1046) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2950 p (ec41470_3400_1g1_3055 p)

private theorem ec41470_3400_1g1_3608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1125 ec41470_3400_1g1_1046) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3607 p (ec41470_3400_1g1_581 p)

private theorem ec41470_3400_1g1_3613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1479) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1479 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3608 p)

private theorem ec41470_3400_1g1_3618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_3400_1g1_491 p) (ec41470_3400_1g1_552 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1394 ec41470_3400_1g1_1490) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2391 p (ec41470_3400_1g1_3587 p)

private theorem ec41470_3400_1g1_3621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1394 ec41470_3400_1g1_1490) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3618 p (ec41470_3400_1g1_613 p)

private theorem ec41470_3400_1g1_3623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1860 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1487 ec41470_3400_1g1_1860) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1487 ec41470_3400_1g1_1860 Bool.false Bool.false (ec41470_3400_1g1_3613 p)

private theorem ec41470_3400_1g1_3629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 645922815999999)) ec41470_3400_1g1_1832) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1832 Bool.true (nat_lit 645922815999999) (ec41470_3400_1g1_3621 p)

private theorem ec41470_3400_1g1_3641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1545 ec41470_3400_1g1_1738) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3519 p (ec41470_3400_1g1_2611 p)

private theorem ec41470_3400_1g1_3647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_607 p))) (Nat.add ec41470_3400_1g1_1038 ec41470_3400_1g1_1055) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3090 p (ec41470_3400_1g1_3054 p)

private theorem ec41470_3400_1g1_3650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_61 ec41470_3400_1g1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1000 ec41470_3400_1g1_1077) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3150 p (ec41470_3400_1g1_3002 p)

private theorem ec41470_3400_1g1_3653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1000 ec41470_3400_1g1_1077) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3650 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3400_1g1_3655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_504 p))) (Nat.add ec41470_3400_1g1_1016 ec41470_3400_1g1_1067) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3124 p (ec41470_3400_1g1_3029 p)

private theorem ec41470_3400_1g1_3657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_1028 → @Eq Real (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_977 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1458 ec41470_3400_1g1_1028) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_977 p) (ec41470_3400_1g1_1025 p) ec41470_3400_1g1_1458 ec41470_3400_1g1_1028 (ec41470_3400_1g1_3647 p)

private theorem ec41470_3400_1g1_3659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_3400_1g1_444 ec41470_3400_1g1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1017 ec41470_3400_1g1_1100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3173 p (ec41470_3400_1g1_2999 p)

private theorem ec41470_3400_1g1_3662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1017 ec41470_3400_1g1_1100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3659 p ec41470_3400_1g1_297

private theorem ec41470_3400_1g1_3664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 126993593008127999887359)) ec41470_3400_1g1_1452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1452 Bool.false (nat_lit 126993593008127999887359) (ec41470_3400_1g1_3653 p)

private theorem ec41470_3400_1g1_3666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1256 → @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1454 ec41470_3400_1g1_1256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2196 p (ec41470_3400_1g1_713 p) (ec41470_3400_1g1_743 p) ec41470_3400_1g1_1454 ec41470_3400_1g1_1256 (ec41470_3400_1g1_3655 p)

private theorem ec41470_3400_1g1_3670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 496068722687999999599)) ec41470_3400_1g1_1466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1466 Bool.false (nat_lit 496068722687999999599) (ec41470_3400_1g1_3662 p)

private theorem ec41470_3400_1g1_3673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2184 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3400_1g1_129 ec41470_3400_1g1_57) (Nat.add ec41470_3400_1g1_1088 ec41470_3400_1g1_957) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3046 p (ec41470_3400_1g1_3166 p)

private theorem ec41470_3400_1g1_3674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1527 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1470 ec41470_3400_1g1_1527) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1470 ec41470_3400_1g1_1527 Bool.false Bool.false (ec41470_3400_1g1_3670 p)

private theorem ec41470_3400_1g1_3697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec41470_3400_1g1_114 ec41470_3400_1g1_443 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_973 ec41470_3400_1g1_1008) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3217 p (ec41470_3400_1g1_3146 p)

private theorem ec41470_3400_1g1_3700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_973 ec41470_3400_1g1_1008) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3697 p ec41470_3400_1g1_296

private theorem ec41470_3400_1g1_3703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_210 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_989 ec41470_3400_1g1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3188 p (ec41470_3400_1g1_3185 p)

private theorem ec41470_3400_1g1_3705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_989 ec41470_3400_1g1_932) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3703 p (ec41470_3400_1g1_364 p)

private theorem ec41470_3400_1g1_3706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_3400_1g1_1435) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1435 Bool.false (nat_lit 9) (ec41470_3400_1g1_3700 p)

private theorem ec41470_3400_1g1_3709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3400_1g1_174 ec41470_3400_1g1_441 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_941 ec41470_3400_1g1_1021) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3289 p (ec41470_3400_1g1_3144 p)

private theorem ec41470_3400_1g1_3711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_941 ec41470_3400_1g1_1021) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3709 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_3400_1g1_3714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 64592281599)) ec41470_3400_1g1_1425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1425 Bool.false (nat_lit 64592281599) (ec41470_3400_1g1_3705 p)

private theorem ec41470_3400_1g1_3717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1911 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1438 ec41470_3400_1g1_1911) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1438 ec41470_3400_1g1_1911 Bool.false Bool.false (ec41470_3400_1g1_3706 p)

private theorem ec41470_3400_1g1_3719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1599 ec41470_3400_1g1_1643) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3365 p (ec41470_3400_1g1_3080 p)

private theorem ec41470_3400_1g1_3721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 4216584142847999996456)) ec41470_3400_1g1_1426) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1426 Bool.true (nat_lit 4216584142847999996456) (ec41470_3400_1g1_3711 p)

private theorem ec41470_3400_1g1_3724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1430 ec41470_3400_1g1_1701) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1430 ec41470_3400_1g1_1701 Bool.false Bool.false (ec41470_3400_1g1_3714 p)

private theorem ec41470_3400_1g1_3726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_304 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1131 ec41470_3400_1g1_1558) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2933 p (ec41470_3400_1g1_3477 p)

private theorem ec41470_3400_1g1_3727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1131 ec41470_3400_1g1_1558) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3726 p (ec41470_3400_1g1_1753 p)

private theorem ec41470_3400_1g1_3735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1432 ec41470_3400_1g1_1924) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1432 ec41470_3400_1g1_1924 Bool.true Bool.false (ec41470_3400_1g1_3721 p)

private theorem ec41470_3400_1g1_3736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1800) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1800 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3727 p)

private theorem ec41470_3400_1g1_3765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_519 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1534 ec41470_3400_1g1_1118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3538 p (ec41470_3400_1g1_2939 p)

private theorem ec41470_3400_1g1_3771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1534 ec41470_3400_1g1_1118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3765 p (ec41470_3400_1g1_2265 p)

private theorem ec41470_3400_1g1_3773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1612 ec41470_3400_1g1_1596) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3323 p (ec41470_3400_1g1_3388 p)

private theorem ec41470_3400_1g1_3776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1791) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1791 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3771 p)

private theorem ec41470_3400_1g1_3781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_713 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1454 ec41470_3400_1g1_1256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3666 p (ec41470_3400_1g1_2646 p)

private theorem ec41470_3400_1g1_3783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1917 ec41470_3400_1g1_1998) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1917 ec41470_3400_1g1_1998 Bool.false Bool.false (ec41470_3400_1g1_3773 p)

private theorem ec41470_3400_1g1_3788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1454 ec41470_3400_1g1_1256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3781 p (ec41470_3400_1g1_2111 p)

private theorem ec41470_3400_1g1_3796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1767) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1767 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3788 p)

private theorem ec41470_3400_1g1_3803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1803 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1769 ec41470_3400_1g1_1803) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1769 ec41470_3400_1g1_1803 Bool.false Bool.false (ec41470_3400_1g1_3796 p)

private theorem ec41470_3400_1g1_3812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1680 ec41470_3400_1g1_1508) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2927 p (ec41470_3400_1g1_3582 p)

private theorem ec41470_3400_1g1_3815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1528 ec41470_3400_1g1_1661) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3567 p (ec41470_3400_1g1_2992 p)

private theorem ec41470_3400_1g1_3819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2019 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1914 ec41470_3400_1g1_2019) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1914 ec41470_3400_1g1_2019 Bool.false Bool.false (ec41470_3400_1g1_3815 p)

private theorem ec41470_3400_1g1_3842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1862 ec41470_3400_1g1_1553) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3458 p (ec41470_3400_1g1_3465 p)

private theorem ec41470_3400_1g1_3844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1498 ec41470_3400_1g1_1043) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3589 p (ec41470_3400_1g1_3069 p)

private theorem ec41470_3400_1g1_3852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1498 ec41470_3400_1g1_1043) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3844 p (ec41470_3400_1g1_2287 p)

private theorem ec41470_3400_1g1_3855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1566 ec41470_3400_1g1_1587) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3498 p (ec41470_3400_1g1_3436 p)

private theorem ec41470_3400_1g1_3857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1744) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1744 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3852 p)

private theorem ec41470_3400_1g1_3863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1972 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1748 ec41470_3400_1g1_1972) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1748 ec41470_3400_1g1_1972 Bool.false Bool.false (ec41470_3400_1g1_3857 p)

private theorem ec41470_3400_1g1_3866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_3400_1g1_482 p) (ec41470_3400_1g1_555 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_949 ec41470_3400_1g1_1507) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3246 p (ec41470_3400_1g1_3573 p)

private theorem ec41470_3400_1g1_3868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_949 ec41470_3400_1g1_1507) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3866 p (ec41470_3400_1g1_614 p)

private theorem ec41470_3400_1g1_3869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 985599)) ec41470_3400_1g1_1727) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1727 Bool.true (nat_lit 985599) (ec41470_3400_1g1_3868 p)

private theorem ec41470_3400_1g1_3872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1967 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1734 ec41470_3400_1g1_1967) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1734 ec41470_3400_1g1_1967 Bool.true Bool.false (ec41470_3400_1g1_3869 p)

private theorem ec41470_3400_1g1_3876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1430 ec41470_3400_1g1_1701) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3724 p (ec41470_3400_1g1_2813 p)

private theorem ec41470_3400_1g1_3880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1950 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1902 ec41470_3400_1g1_1950) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1902 ec41470_3400_1g1_1950 Bool.false Bool.false (ec41470_3400_1g1_3876 p)

private theorem ec41470_3400_1g1_3882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_977 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1458 ec41470_3400_1g1_1028) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3657 p (ec41470_3400_1g1_3086 p)

private theorem ec41470_3400_1g1_3885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1458 ec41470_3400_1g1_1028) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3882 p (ec41470_3400_1g1_2295 p)

private theorem ec41470_3400_1g1_3887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1630 ec41470_3400_1g1_1834) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3270 p (ec41470_3400_1g1_3629 p)

private theorem ec41470_3400_1g1_3890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1699) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1699 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3885 p)

private theorem ec41470_3400_1g1_3894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2029 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1953 ec41470_3400_1g1_2029) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1953 ec41470_3400_1g1_2029 Bool.true Bool.true (ec41470_3400_1g1_3887 p)

private theorem ec41470_3400_1g1_3896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1854 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1709 ec41470_3400_1g1_1854) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1709 ec41470_3400_1g1_1854 Bool.false Bool.false (ec41470_3400_1g1_3890 p)

private theorem ec41470_3400_1g1_3901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1624 ec41470_3400_1g1_1928) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3316 p (ec41470_3400_1g1_3641 p)

private theorem ec41470_3400_1g1_3905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec41470_3400_1g1_56 ec41470_3400_1g1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_915 ec41470_3400_1g1_1449) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3288 p (ec41470_3400_1g1_3673 p)

private theorem ec41470_3400_1g1_3907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_915 ec41470_3400_1g1_1449) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3905 p ec41470_3400_1g1_292

private theorem ec41470_3400_1g1_3911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.mul (Nat.succ (nat_lit 2559)) ec41470_3400_1g1_1652) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2189 p ec41470_3400_1g1_1652 Bool.false (nat_lit 2559) (ec41470_3400_1g1_3907 p)

private theorem ec41470_3400_1g1_3914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1892 ec41470_3400_1g1_1794) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2871 p (ec41470_3400_1g1_3776 p)

private theorem ec41470_3400_1g1_3932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1687 ec41470_3400_1g1_1956) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2874 p (ec41470_3400_1g1_3842 p)

private theorem ec41470_3400_1g1_3940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1470 ec41470_3400_1g1_1527) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3674 p (ec41470_3400_1g1_3563 p)

private theorem ec41470_3400_1g1_3943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1988 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1874 ec41470_3400_1g1_1988) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1874 ec41470_3400_1g1_1988 Bool.false Bool.false (ec41470_3400_1g1_3940 p)

private theorem ec41470_3400_1g1_3950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1503 ec41470_3400_1g1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3605 p (ec41470_3400_1g1_3664 p)

private theorem ec41470_3400_1g1_3953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1625 ec41470_3400_1g1_1908) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3320 p (ec41470_3400_1g1_3855 p)

private theorem ec41470_3400_1g1_3963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1634 ec41470_3400_1g1_1657) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3156 p (ec41470_3400_1g1_3911 p)

private theorem ec41470_3400_1g1_3966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_1970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1931 ec41470_3400_1g1_1970) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_1931 ec41470_3400_1g1_1970 Bool.false Bool.false (ec41470_3400_1g1_3963 p)

private theorem ec41470_3400_1g1_3969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1872 ec41470_3400_1g1_1995) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3357 p (ec41470_3400_1g1_3914 p)

private theorem ec41470_3400_1g1_3971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2063 ec41470_3400_1g1_2032) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_2063 ec41470_3400_1g1_2032 Bool.false Bool.false (ec41470_3400_1g1_3969 p)

private theorem ec41470_3400_1g1_3974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1432 ec41470_3400_1g1_1924) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3735 p (ec41470_3400_1g1_3719 p)

private theorem ec41470_3400_1g1_3977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1709 ec41470_3400_1g1_1854) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3896 p (ec41470_3400_1g1_3532 p)

private theorem ec41470_3400_1g1_3980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1438 ec41470_3400_1g1_1911) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3717 p (ec41470_3400_1g1_3812 p)

private theorem ec41470_3400_1g1_3981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1769 ec41470_3400_1g1_1803) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3803 p (ec41470_3400_1g1_3736 p)

private theorem ec41470_3400_1g1_3987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1917 ec41470_3400_1g1_1998) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3783 p (ec41470_3400_1g1_3901 p)

private theorem ec41470_3400_1g1_3989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1487 ec41470_3400_1g1_1860) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3623 p (ec41470_3400_1g1_3950 p)

private theorem ec41470_3400_1g1_3998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1914 ec41470_3400_1g1_2019) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3819 p (ec41470_3400_1g1_3932 p)

private theorem ec41470_3400_1g1_4001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2066 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2085 ec41470_3400_1g1_2066) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_2085 ec41470_3400_1g1_2066 Bool.false Bool.false (ec41470_3400_1g1_3998 p)

private theorem ec41470_3400_1g1_4010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1748 ec41470_3400_1g1_1972) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3863 p (ec41470_3400_1g1_3977 p)

private theorem ec41470_3400_1g1_4015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1874 ec41470_3400_1g1_1988) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3943 p (ec41470_3400_1g1_3953 p)

private theorem ec41470_3400_1g1_4017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1734 ec41470_3400_1g1_1967) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3872 p (ec41470_3400_1g1_3981 p)

private theorem ec41470_3400_1g1_4020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1902 ec41470_3400_1g1_1950) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3880 p (ec41470_3400_1g1_3989 p)

private theorem ec41470_3400_1g1_4022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2041 ec41470_3400_1g1_2054) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_2041 ec41470_3400_1g1_2054 Bool.false Bool.false (ec41470_3400_1g1_4020 p)

private theorem ec41470_3400_1g1_4028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1931 ec41470_3400_1g1_1970) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3966 p (ec41470_3400_1g1_3980 p)

private theorem ec41470_3400_1g1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_1953 ec41470_3400_1g1_2029) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3894 p (ec41470_3400_1g1_4017 p)

private theorem ec41470_3400_1g1_4043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2140 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2105 ec41470_3400_1g1_2140) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2200 p ec41470_3400_1g1_2105 ec41470_3400_1g1_2140 Bool.true Bool.false (ec41470_3400_1g1_4042 p)

private theorem ec41470_3400_1g1_4051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2063 ec41470_3400_1g1_2032) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_3971 p (ec41470_3400_1g1_4010 p)

private theorem ec41470_3400_1g1_4057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2085 ec41470_3400_1g1_2066) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4001 p (ec41470_3400_1g1_4028 p)

private theorem ec41470_3400_1g1_4060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) ec41470_3400_1g1_2266 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2168 ec41470_3400_1g1_2266) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_2304 p (ec41470_3400_1g1_4057 p)

private theorem ec41470_3400_1g1_4061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2041 ec41470_3400_1g1_2054) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4022 p (ec41470_3400_1g1_4015 p)

private theorem ec41470_3400_1g1_4067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2105 ec41470_3400_1g1_2140) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4043 p (ec41470_3400_1g1_4051 p)

private theorem ec41470_3400_1g1_4075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2184 p) (Nat.add ec41470_3400_1g1_2168 ec41470_3400_1g1_2266) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_4060 p (ec41470_3400_1g1_4067 p)

private theorem ec41470_3400_1g1_4078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p))) ↦ ec41470_3400_1g1_2380 p (ec41470_3400_1g1_2386 p (ec41470_3400_1g1_2200 p ec41470_3400_1g1_2152 ec41470_3400_1g1_2146 Bool.true Bool.false (ec41470_3400_1g1_2200 p ec41470_3400_1g1_2043 ec41470_3400_1g1_2073 Bool.true Bool.false (ec41470_3400_1g1_2200 p ec41470_3400_1g1_1848 ec41470_3400_1g1_1978 Bool.true Bool.true (ec41470_3400_1g1_2200 p ec41470_3400_1g1_1719 ec41470_3400_1g1_960 Bool.true Bool.true (ec41470_3400_1g1_2189 p ec41470_3400_1g1_1713 Bool.true (nat_lit 2559) (ec41470_3400_1g1_2654 p (ec41470_3400_1g1_1185 p (ec41470_3400_1g1_542 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p) h) (ec41470_3400_1g1_2368 p)))) (ec41470_3400_1g1_3310 p)) (ec41470_3400_1g1_3974 p)) (ec41470_3400_1g1_3987 p)) (ec41470_3400_1g1_4061 p)) (ec41470_3400_1g1_4075 p)) ((by decide +kernel))

private theorem ec41470_3400_1g1_4079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @Classical.byContradiction (ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_4078 p)

private theorem ec41470_3400_1g1_4081_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) → And (ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p)) (And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p)) (And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p))) (ec41470_3400_1g1_4079 p)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842_oai
