-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3339_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:36:29.408423+00:00
-- url     : https://prove2.me/submissions/d1975add-d148-4b63-9edb-2067ede51d34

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
import Definitions.hex_8e.hex_08.Def_OAIQ842AE013
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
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
import Theorems.hex_3b.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_L_neg_q842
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
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_d7.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_e5.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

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

private theorem ec41470_3772_1_10 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3772_1_19 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 7)

private theorem ec41470_3772_1_60 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_10 p).2

private theorem ec41470_3772_1_61 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_3772_1_64 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

private theorem ec41470_3772_1_70 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3772_1_61 p r).1

private theorem ec41470_3772_1_87 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec41470_3772_1_64 (nat_lit 0)

private theorem ec41470_3772_1_105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (ec41470_3772_1_3 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3772_1_3 p)

private theorem ec41470_3772_1_140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_60 p).2.2.2.2.1

private theorem ec41470_3772_1_145 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec41470_3772_1_87 (nat_lit 1)

private theorem ec41470_3772_1_186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LE.le Real Real.instLE (ec41470_3772_1_117 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3772_1_117 p)

private theorem ec41470_3772_1_218 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec41470_3772_1_254 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_259 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec41470_3772_1_173 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_265 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_274 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1382920) ec41470_3772_1_158 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_280 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s ec41470_3772_1_158 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_158 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_294 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) ec41470_3772_1_158) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec41470_3772_1_158

private theorem ec41470_3772_1_303 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_304 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s ec41470_3772_1_173 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_306 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec41470_3772_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec41470_3772_1_173

private theorem ec41470_3772_1_333 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_337 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_313 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_354 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17874000) ec41470_3772_1_313 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_360 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s ec41470_3772_1_313 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_363 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec41470_3772_1_313) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec41470_3772_1_313

private theorem ec41470_3772_1_416 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec41470_3772_1_420 :
    @LE.le Real Real.instLE ec41470_3772_1_228 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec41470_3772_1_228 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec41470_3772_1_421 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec41470_3772_1_423 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 7) (nat_lit 256) (nat_lit 718) (nat_lit 719) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec41470_3772_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (ec41470_3772_1_3 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_105 p ec41470_3772_1_89 ((by decide +kernel))).2

private theorem ec41470_3772_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_3 p) → @LE.le Real Real.instLE (ec41470_3772_1_3 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_105 p ec41470_3772_1_83 ((by decide +kernel))).2

private theorem ec41470_3772_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_483 p).2.1

private theorem ec41470_3772_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_3 p) ec41470_3772_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_482 p).2.1

private theorem ec41470_3772_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_79)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_79)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3772_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_117 p) → @LE.le Real Real.instLE (ec41470_3772_1_117 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_79) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_186 p ec41470_3772_1_79 ((by decide +kernel))).2

private theorem ec41470_3772_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_3 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3772_1_3 p) (ec41470_3772_1_117 p) (ec41470_3772_1_140 p)

private theorem ec41470_3772_1_696 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec41470_3772_1_564 ec41470_3772_1_113) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec41470_3772_1_113) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec41470_3772_1_113) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec41470_3772_1_564 ec41470_3772_1_113 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec41470_3772_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3772_1_552 (ec41470_3772_1_117 p)) (ec41470_3772_1_117 p) Bool.false (nat_lit 64) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3772_1_552 (ec41470_3772_1_117 p) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 64))

private theorem ec41470_3772_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3772_1_722 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_722 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_722 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_722 p))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_722 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3772_1_722 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_722 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3772_1_722 p))) (@LE.le Real Real.instLE (ec41470_3772_1_722 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3772_1_722 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3772_1_722 p)

private theorem ec41470_3772_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_47 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_775 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_47 p r) → @LT.lt Real Real.instLT (ec41470_3772_1_775 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_47 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_775 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_47 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3772_1_775 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_47 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_775 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_47 p r) → @LE.le Real Real.instLE (ec41470_3772_1_775 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_47 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_775 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_47 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3772_1_775 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_47 p r) → @LE.le Real Real.instLE (ec41470_3772_1_47 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_775 p) → @LE.le Real Real.instLE (ec41470_3772_1_775 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_47 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_775 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_47 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_775 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)

private theorem ec41470_3772_1_842 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_158 d) :=
  ec41470_3772_1_281 ec41470_3772_1_728

private theorem ec41470_3772_1_843 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_158 d) :=
  ec41470_3772_1_265 ec41470_3772_1_718

private theorem ec41470_3772_1_845 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_158 d) :=
  ec41470_3772_1_281 ec41470_3772_1_718

private theorem ec41470_3772_1_846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 ec41470_3772_1_158 ec41470_3772_1_728 :=
  ec41470_3772_1_280 ec41470_3772_1_728

private theorem ec41470_3772_1_847 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718 d t :=
  ec41470_3772_1_294 ec41470_3772_1_718

private theorem ec41470_3772_1_849 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_158 d) :=
  ec41470_3772_1_265 ec41470_3772_1_728

private theorem ec41470_3772_1_850 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 d t :=
  ec41470_3772_1_294 ec41470_3772_1_728

private theorem ec41470_3772_1_852 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718 ec41470_3772_1_158 ec41470_3772_1_718 :=
  ec41470_3772_1_280 ec41470_3772_1_718

private theorem ec41470_3772_1_854 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_841 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_841 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_841

private theorem ec41470_3772_1_855 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_841

private theorem ec41470_3772_1_866 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_848 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_848 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_848

private theorem ec41470_3772_1_872 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_848 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_848 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_848

private theorem ec41470_3772_1_873 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_841

private theorem ec41470_3772_1_875 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_848 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_848 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_848

private theorem ec41470_3772_1_879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LT.lt Real Real.instLT (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LE.le Real Real.instLE (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_580 p) → @LE.le Real Real.instLE (ec41470_3772_1_580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_579 p) → @LE.le Real Real.instLE (ec41470_3772_1_579 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_579 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_579 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)

private theorem ec41470_3772_1_902 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815

private theorem ec41470_3772_1_904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_254 (ec41470_3772_1_788 p)

private theorem ec41470_3772_1_906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p) ec41470_3772_1_173 (ec41470_3772_1_788 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_304 (ec41470_3772_1_788 p)

private theorem ec41470_3772_1_907 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 ec41470_3772_1_122 ec41470_3772_1_815 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815

private theorem ec41470_3772_1_909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_306 (ec41470_3772_1_788 p)

private theorem ec41470_3772_1_910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_303 (ec41470_3772_1_788 p)

private theorem ec41470_3772_1_912 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815

private theorem ec41470_3772_1_914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_899 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_899 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_899 p)

private theorem ec41470_3772_1_921 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_908

private theorem ec41470_3772_1_925 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_908

private theorem ec41470_3772_1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_899 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_899 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_899 p)

private theorem ec41470_3772_1_998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p)

private theorem ec41470_3772_1_1000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p)

private theorem ec41470_3772_1_1012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p) ec41470_3772_1_88 (ec41470_3772_1_936 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p)

private theorem ec41470_3772_1_1021 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 ec41470_3772_1_313 ec41470_3772_1_900 :=
  ec41470_3772_1_360 ec41470_3772_1_900

private theorem ec41470_3772_1_1022 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_313 d) :=
  ec41470_3772_1_337 ec41470_3772_1_900

private theorem ec41470_3772_1_1023 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 d t :=
  ec41470_3772_1_333 ec41470_3772_1_901

private theorem ec41470_3772_1_1025 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 d) :=
  ec41470_3772_1_363 ec41470_3772_1_901

private theorem ec41470_3772_1_1026 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 d) :=
  ec41470_3772_1_363 ec41470_3772_1_900

private theorem ec41470_3772_1_1029 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_313 ec41470_3772_1_901 :=
  ec41470_3772_1_360 ec41470_3772_1_901

private theorem ec41470_3772_1_1032 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_313 d) :=
  ec41470_3772_1_337 ec41470_3772_1_901

private theorem ec41470_3772_1_1035 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 d t :=
  ec41470_3772_1_333 ec41470_3772_1_900

private theorem ec41470_3772_1_1036 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1037 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1031

private theorem ec41470_3772_1_1038 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1039 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1031

private theorem ec41470_3772_1_1040 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1041 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1031 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1031

private theorem ec41470_3772_1_1042 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1031 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1031 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1031

private theorem ec41470_3772_1_1044 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1045 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1030

private theorem ec41470_3772_1_1046 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1031 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1031 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1031 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1031

private theorem ec41470_3772_1_1052 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1053 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1055 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1058 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 ec41470_3772_1_189 ec41470_3772_1_956 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1059 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 ec41470_3772_1_172 ec41470_3772_1_951 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1060 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951

private theorem ec41470_3772_1_1061 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956

private theorem ec41470_3772_1_1065 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1054

private theorem ec41470_3772_1_1066 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1054 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1054

private theorem ec41470_3772_1_1067 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1050

private theorem ec41470_3772_1_1068 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1050 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1050 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1050

private theorem ec41470_3772_1_1069 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1050 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1050

private theorem ec41470_3772_1_1077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p)

private theorem ec41470_3772_1_1079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_170 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p)

private theorem ec41470_3772_1_1080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) ec41470_3772_1_179 (ec41470_3772_1_973 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p)

private theorem ec41470_3772_1_1081 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1082 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1085 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_123 ec41470_3772_1_989 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989

private theorem ec41470_3772_1_1086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_179 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p)

private theorem ec41470_3772_1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) ec41470_3772_1_170 (ec41470_3772_1_974 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p)

private theorem ec41470_3772_1_1088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 270348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 270348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 270348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_170 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p)

private theorem ec41470_3772_1_1089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_179 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p)

private theorem ec41470_3772_1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4897824) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4897824) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4897824) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p)

private theorem ec41470_3772_1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1076 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1076 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1076 p)

private theorem ec41470_3772_1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1095 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1095 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1095 p)

private theorem ec41470_3772_1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1076 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1076 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1076 p)

private theorem ec41470_3772_1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1076 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1076 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1076 p)

private theorem ec41470_3772_1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1095 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1095 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1095 p)

private theorem ec41470_3772_1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Neg.neg Real Real.instNeg (ec41470_3772_1_1092 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1092 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec41470_3772_1_1092 p)

private theorem ec41470_3772_1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1095 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1095 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1095 p)

private theorem ec41470_3772_1_1181 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3772_1_797) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec41470_3772_1_797 Bool.false (nat_lit 10000000000) (nat_lit 1) ec41470_3772_1_696

private theorem ec41470_3772_1_1202 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) ec41470_3772_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1031 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_128)) (Nat.mul n ec41470_3772_1_387) :=
  ec41470_3772_1_1037 ec41470_3772_1_128 ec41470_3772_1_387

private theorem ec41470_3772_1_1210 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) ec41470_3772_1_387 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1030 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_128)) (Nat.mul n ec41470_3772_1_387) :=
  ec41470_3772_1_1036 ec41470_3772_1_128 ec41470_3772_1_387

private theorem ec41470_3772_1_1216 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 d t :=
  ec41470_3772_1_254 ec41470_3772_1_1148

private theorem ec41470_3772_1_1217 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 ec41470_3772_1_173 ec41470_3772_1_1148 :=
  ec41470_3772_1_304 ec41470_3772_1_1148

private theorem ec41470_3772_1_1219 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  ec41470_3772_1_306 ec41470_3772_1_1148

private theorem ec41470_3772_1_1220 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  ec41470_3772_1_303 ec41470_3772_1_1148

private theorem ec41470_3772_1_1226 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1218

private theorem ec41470_3772_1_1231 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec41470_3772_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec41470_3772_1_1218

private theorem ec41470_3772_1_1234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_254 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_254 (ec41470_3772_1_1167 p)

private theorem ec41470_3772_1_1245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) ec41470_3772_1_173 (ec41470_3772_1_1168 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_304 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p) ec41470_3772_1_173 (ec41470_3772_1_1167 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_304 (ec41470_3772_1_1167 p)

private theorem ec41470_3772_1_1247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_303 (ec41470_3772_1_1167 p)

private theorem ec41470_3772_1_1250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_306 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_303 (ec41470_3772_1_1168 p)

private theorem ec41470_3772_1_1253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_173 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_306 (ec41470_3772_1_1167 p)

private theorem ec41470_3772_1_1256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1235 p)

private theorem ec41470_3772_1_1257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1235 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1235 p)

private theorem ec41470_3772_1_1258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1242 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1242 p)

private theorem ec41470_3772_1_1259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1242 p)

private theorem ec41470_3772_1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_1302 p r))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_1302 p r))) (ec41470_3772_1_1302 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3772_1_1302 p r)

private theorem ec41470_3772_1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_1301 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_1301 p))) (ec41470_3772_1_1301 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3772_1_1301 p)

private theorem ec41470_3772_1_1322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3772_1_1301 p))) (ec41470_3772_1_1301 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_1318 p).2

private theorem ec41470_3772_1_1323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3772_1_1301 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_1318 p).1

private theorem ec41470_3772_1_1424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 ec41470_3772_1_114 ec41470_3772_1_582 :=
  ec41470_3772_1_850 ec41470_3772_1_114 ec41470_3772_1_69 ec41470_3772_1_582 ec41470_3772_1_846

private theorem ec41470_3772_1_1425 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718 ec41470_3772_1_114 ec41470_3772_1_578 :=
  ec41470_3772_1_847 ec41470_3772_1_114 ec41470_3772_1_62 ec41470_3772_1_578 ec41470_3772_1_852

private theorem ec41470_3772_1_1431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p) ec41470_3772_1_119 (ec41470_3772_1_1399 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p)

private theorem ec41470_3772_1_1433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1263021060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1263021060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1263021060) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_119 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p)

private theorem ec41470_3772_1_1434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1263021060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1263021060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1263021060) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_119 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p)

private theorem ec41470_3772_1_1437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1432 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1432 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1432 p)

private theorem ec41470_3772_1_1472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (ec41470_3772_1_1462 p) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3772_1_1462 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_1462 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec41470_3772_1_1462 p)

private theorem ec41470_3772_1_1477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p) ec41470_3772_1_109 (ec41470_3772_1_600 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_904 p ec41470_3772_1_109 (ec41470_3772_1_118 p) (ec41470_3772_1_600 p) (ec41470_3772_1_906 p)

private theorem ec41470_3772_1_1486 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 ec41470_3772_1_49 ec41470_3772_1_345 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 ec41470_3772_1_49 ec41470_3772_1_587 ec41470_3772_1_345 ec41470_3772_1_907

private theorem ec41470_3772_1_1515 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 ec41470_3772_1_668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1218 ec41470_3772_1_668 ec41470_3772_1_689 Bool.true Bool.false

private theorem ec41470_3772_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) ec41470_3772_1_668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_668 ec41470_3772_1_689 Bool.true Bool.false

private theorem ec41470_3772_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_1320 p) ec41470_3772_1_596) (ec41470_3772_1_1320 p) Bool.false (nat_lit 1) (nat_lit 7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right_q842 (ec41470_3772_1_1320 p) ec41470_3772_1_596 Bool.false (nat_lit 1) (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec41470_3772_1_565 Bool.false (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 7)))

private theorem ec41470_3772_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158500224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158500224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158500224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_298 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p)

private theorem ec41470_3772_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158500224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158500224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158500224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p)

private theorem ec41470_3772_1_1553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) ec41470_3772_1_298 (ec41470_3772_1_1532 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p)

private theorem ec41470_3772_1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158500224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158500224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158500224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_298 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p)

private theorem ec41470_3772_1_1556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1555 p)

private theorem ec41470_3772_1_1557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1555 p)

private theorem ec41470_3772_1_1558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1555 p)

private theorem ec41470_3772_1_1559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1555 p)

private theorem ec41470_3772_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1555 p)

private theorem ec41470_3772_1_1564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p) ec41470_3772_1_2 (ec41470_3772_1_319 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p) ec41470_3772_1_2 (ec41470_3772_1_722 p) (ec41470_3772_1_319 p) (ec41470_3772_1_1012 p)

private theorem ec41470_3772_1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324474242048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324474242048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324474242048) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p)

private theorem ec41470_3772_1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324474242048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324474242048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324474242048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_177 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p)

private theorem ec41470_3772_1_1575 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_184 ec41470_3772_1_727 :=
  ec41470_3772_1_1023 ec41470_3772_1_184 ec41470_3772_1_73 ec41470_3772_1_727 ec41470_3772_1_1029

private theorem ec41470_3772_1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) ec41470_3772_1_177 (ec41470_3772_1_1545 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p)

private theorem ec41470_3772_1_1577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 ec41470_3772_1_184 ec41470_3772_1_720 :=
  ec41470_3772_1_1035 ec41470_3772_1_184 ec41470_3772_1_62 ec41470_3772_1_720 ec41470_3772_1_1021

private theorem ec41470_3772_1_1578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324474242048) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324474242048) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324474242048) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_177 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p)

private theorem ec41470_3772_1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1574 p)

private theorem ec41470_3772_1_1582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1574 p)

private theorem ec41470_3772_1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1574 p)

private theorem ec41470_3772_1_1585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1574 p)

private theorem ec41470_3772_1_1603 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 ec41470_3772_1_94 ec41470_3772_1_809 :=
  ec41470_3772_1_1052 ec41470_3772_1_94 ec41470_3772_1_69 ec41470_3772_1_809 ec41470_3772_1_1059

private theorem ec41470_3772_1_1604 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 ec41470_3772_1_116 ec41470_3772_1_806 :=
  ec41470_3772_1_1055 ec41470_3772_1_116 ec41470_3772_1_73 ec41470_3772_1_806 ec41470_3772_1_1058

private theorem ec41470_3772_1_1605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50176440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50176440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50176440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_301 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p)

private theorem ec41470_3772_1_1607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) ec41470_3772_1_301 (ec41470_3772_1_1567 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p)

private theorem ec41470_3772_1_1608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50176440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50176440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50176440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_301 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p)

private theorem ec41470_3772_1_1610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50176440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50176440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50176440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p)

private theorem ec41470_3772_1_1612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1609 p)

private theorem ec41470_3772_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1609 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1609 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1609 p)

private theorem ec41470_3772_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1609 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1609 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1609 p)

private theorem ec41470_3772_1_1616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1609 p)

private theorem ec41470_3772_1_1618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1609 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1609 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1609 p)

private theorem ec41470_3772_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) ec41470_3772_1_107 (ec41470_3772_1_818 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1077 p ec41470_3772_1_107 (ec41470_3772_1_118 p) (ec41470_3772_1_818 p) (ec41470_3772_1_1087 p)

private theorem ec41470_3772_1_1624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) ec41470_3772_1_112 (ec41470_3772_1_821 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1093 p ec41470_3772_1_112 (ec41470_3772_1_118 p) (ec41470_3772_1_821 p) (ec41470_3772_1_1080 p)

private theorem ec41470_3772_1_1627 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_718 ec41470_3772_1_51 ec41470_3772_1_336 :=
  ec41470_3772_1_847 ec41470_3772_1_51 ec41470_3772_1_69 ec41470_3772_1_336 ec41470_3772_1_1425

private theorem ec41470_3772_1_1629 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec41470_3772_1_158 ec41470_3772_1_728 ec41470_3772_1_51 ec41470_3772_1_336 :=
  ec41470_3772_1_850 ec41470_3772_1_51 ec41470_3772_1_62 ec41470_3772_1_336 ec41470_3772_1_1424

private theorem ec41470_3772_1_1630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_0 ec41470_3772_1_342 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085

private theorem ec41470_3772_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) ec41470_3772_1_128 ec41470_3772_1_296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_128) (Nat.mul n ec41470_3772_1_296) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1579 p ec41470_3772_1_128 ec41470_3772_1_296

private theorem ec41470_3772_1_1633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) ec41470_3772_1_428 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_128)) (Nat.mul n ec41470_3772_1_428) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1557 p ec41470_3772_1_128 ec41470_3772_1_428

private theorem ec41470_3772_1_1661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1263021064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1263021064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1263021064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_183 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p)

private theorem ec41470_3772_1_1662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) ec41470_3772_1_183 (ec41470_3772_1_1637 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p)

private theorem ec41470_3772_1_1665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1263021064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1263021064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1263021064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_183 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p)

private theorem ec41470_3772_1_1666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1263021064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1263021064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1263021064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p)

private theorem ec41470_3772_1_1674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4952108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4952108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4952108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_188 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p)

private theorem ec41470_3772_1_1675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) ec41470_3772_1_188 (ec41470_3772_1_1650 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p)

private theorem ec41470_3772_1_1676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4952108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4952108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4952108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p)

private theorem ec41470_3772_1_1678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4952108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4952108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4952108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_188 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p)

private theorem ec41470_3772_1_1680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1679 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1679 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1679 p)

private theorem ec41470_3772_1_1682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1679 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1679 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1679 p)

private theorem ec41470_3772_1_1687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_788 p) ec41470_3772_1_12 ec41470_3772_1_332 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_904 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1477 p)

private theorem ec41470_3772_1_1730 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 ec41470_3772_1_109 ec41470_3772_1_1017 :=
  ec41470_3772_1_1216 ec41470_3772_1_109 ec41470_3772_1_71 ec41470_3772_1_1017 ec41470_3772_1_1217

private theorem ec41470_3772_1_1746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) ec41470_3772_1_109 (ec41470_3772_1_600 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1234 p ec41470_3772_1_109 ec41470_3772_1_817 (ec41470_3772_1_600 p) (ec41470_3772_1_1245 p)

private theorem ec41470_3772_1_1747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p) ec41470_3772_1_109 ec41470_3772_1_1017 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1236 p ec41470_3772_1_109 (ec41470_3772_1_180 p) ec41470_3772_1_1017 (ec41470_3772_1_1246 p)

private theorem ec41470_3772_1_1750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)

private theorem ec41470_3772_1_1752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) ec41470_3772_1_95 (ec41470_3772_1_1739 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)

private theorem ec41470_3772_1_1755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p)

private theorem ec41470_3772_1_1763 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_99 ec41470_3772_1_577 :=
  ec41470_3772_1_1023 ec41470_3772_1_99 ec41470_3772_1_62 ec41470_3772_1_577 ec41470_3772_1_1575

private theorem ec41470_3772_1_1764 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 ec41470_3772_1_99 ec41470_3772_1_577 :=
  ec41470_3772_1_1035 ec41470_3772_1_99 ec41470_3772_1_73 ec41470_3772_1_577 ec41470_3772_1_1577

private theorem ec41470_3772_1_1777 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 ec41470_3772_1_24 ec41470_3772_1_357 :=
  ec41470_3772_1_1052 ec41470_3772_1_24 ec41470_3772_1_587 ec41470_3772_1_357 ec41470_3772_1_1603

private theorem ec41470_3772_1_1778 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 ec41470_3772_1_42 ec41470_3772_1_404 :=
  ec41470_3772_1_1055 ec41470_3772_1_42 ec41470_3772_1_587 ec41470_3772_1_404 ec41470_3772_1_1604

private theorem ec41470_3772_1_1790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) ec41470_3772_1_18 ec41470_3772_1_335 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1077 p ec41470_3772_1_18 (ec41470_3772_1_597 p) ec41470_3772_1_335 (ec41470_3772_1_1623 p)

private theorem ec41470_3772_1_1791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) ec41470_3772_1_17 ec41470_3772_1_399 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1093 p ec41470_3772_1_17 (ec41470_3772_1_598 p) ec41470_3772_1_399 (ec41470_3772_1_1624 p)

private theorem ec41470_3772_1_1817 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901 ec41470_3772_1_7 ec41470_3772_1_338 :=
  ec41470_3772_1_1023 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1763

private theorem ec41470_3772_1_1818 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900 ec41470_3772_1_7 ec41470_3772_1_338 :=
  ec41470_3772_1_1035 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1764

private theorem ec41470_3772_1_1827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p) ec41470_3772_1_12 ec41470_3772_1_332 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1234 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1746 p)

private theorem ec41470_3772_1_1829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p) ec41470_3772_1_57 ec41470_3772_1_385 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p) ec41470_3772_1_57 (ec41470_3772_1_1301 p) ec41470_3772_1_385 (ec41470_3772_1_1431 p)

private theorem ec41470_3772_1_1837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148 ec41470_3772_1_12 ec41470_3772_1_332 :=
  ec41470_3772_1_1216 ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 ec41470_3772_1_1730

private theorem ec41470_3772_1_1842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1167 p) ec41470_3772_1_12 ec41470_3772_1_332 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1236 p ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 (ec41470_3772_1_1747 p)

private theorem ec41470_3772_1_1852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_901) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 (nat_lit 1)) :=
  ec41470_3772_1_1025 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3772_1_1817

private theorem ec41470_3772_1_1853 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec41470_3772_1_313 ec41470_3772_1_900) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_313 (nat_lit 1)) :=
  ec41470_3772_1_1026 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3772_1_1818

private theorem ec41470_3772_1_1878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) ec41470_3772_1_199 (ec41470_3772_1_1415 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1552 p ec41470_3772_1_199 (ec41470_3772_1_598 p) (ec41470_3772_1_1415 p) (ec41470_3772_1_1553 p)

private theorem ec41470_3772_1_1880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_1462 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_1320 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 7))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3772_1_1462 p) (ec41470_3772_1_1320 p) Bool.false (nat_lit 1) (nat_lit 7) (ec41470_3772_1_1536 p) ((by decide +kernel))).1 (ec41470_3772_1_1323 p)

private theorem ec41470_3772_1_1895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) ec41470_3772_1_91 (ec41470_3772_1_1239 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1572 p ec41470_3772_1_91 (ec41470_3772_1_1092 p) (ec41470_3772_1_1239 p) (ec41470_3772_1_1576 p)

private theorem ec41470_3772_1_1906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) ec41470_3772_1_168 ec41470_3772_1_991 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1610 p ec41470_3772_1_168 (ec41470_3772_1_1332 p) ec41470_3772_1_991 (ec41470_3772_1_1607 p)

private theorem ec41470_3772_1_1918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) ec41470_3772_1_115 (ec41470_3772_1_1402 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1666 p ec41470_3772_1_115 (ec41470_3772_1_1092 p) (ec41470_3772_1_1402 p) (ec41470_3772_1_1662 p)

private theorem ec41470_3772_1_1921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) ec41470_3772_1_97 (ec41470_3772_1_1238 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1676 p ec41470_3772_1_97 (ec41470_3772_1_1332 p) (ec41470_3772_1_1238 p) (ec41470_3772_1_1675 p)

private theorem ec41470_3772_1_1946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) ec41470_3772_1_31 (ec41470_3772_1_1482 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) ec41470_3772_1_31 (ec41470_3772_1_1320 p) (ec41470_3772_1_1482 p) (ec41470_3772_1_1752 p)

private theorem ec41470_3772_1_1948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) ec41470_3772_1_43 ec41470_3772_1_380 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1572 p ec41470_3772_1_43 (ec41470_3772_1_1113 p) ec41470_3772_1_380 (ec41470_3772_1_1895 p)

private theorem ec41470_3772_1_1952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) ec41470_3772_1_103 ec41470_3772_1_629 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1610 p ec41470_3772_1_103 ec41470_3772_1_587 ec41470_3772_1_629 (ec41470_3772_1_1906 p)

private theorem ec41470_3772_1_1953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) ec41470_3772_1_120 (ec41470_3772_1_1255 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1552 p ec41470_3772_1_120 (ec41470_3772_1_597 p) (ec41470_3772_1_1255 p) (ec41470_3772_1_1878 p)

private theorem ec41470_3772_1_1962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7441876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7441876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7441876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7441876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7441876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7441876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7441876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7441876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7441876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)

private theorem ec41470_3772_1_1967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1965 p r)

private theorem ec41470_3772_1_1984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) ec41470_3772_1_40 ec41470_3772_1_409 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1676 p ec41470_3772_1_40 (ec41470_3772_1_1113 p) ec41470_3772_1_409 (ec41470_3772_1_1921 p)

private theorem ec41470_3772_1_1985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) ec41470_3772_1_35 ec41470_3772_1_366 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1666 p ec41470_3772_1_35 (ec41470_3772_1_1301 p) ec41470_3772_1_366 (ec41470_3772_1_1918 p)

private theorem ec41470_3772_1_1987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_587 ec41470_3772_1_886 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3772_1_587) (Nat.mul n ec41470_3772_1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1969 p r ec41470_3772_1_587 ec41470_3772_1_886

private theorem ec41470_3772_1_1991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_118 p) ec41470_3772_1_1178 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec41470_3772_1_118 p)) (Nat.mul n ec41470_3772_1_1178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1969 p r (ec41470_3772_1_118 p) ec41470_3772_1_1178

private theorem ec41470_3772_1_1993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p)) ec41470_3772_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_177 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1578 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 324474242048)) (ec41470_3772_1_1948 p)

private theorem ec41470_3772_1_1996 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.mul (Nat.succ (nat_lit 255)) ec41470_3772_1_648) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1218 ec41470_3772_1_648 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1218 ec41470_3772_1_71 ec41470_3772_1_817 ec41470_3772_1_445 ec41470_3772_1_384 (ec41470_3772_1_1219 ec41470_3772_1_109 ec41470_3772_1_71 ec41470_3772_1_1017 ec41470_3772_1_1217) (ec41470_3772_1_1220 ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 ec41470_3772_1_1730) ec41470_3772_1_1181)

private theorem ec41470_3772_1_1998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) ec41470_3772_1_56 ec41470_3772_1_355 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1610 p ec41470_3772_1_56 ec41470_3772_1_228 ec41470_3772_1_355 (ec41470_3772_1_1952 p)

private theorem ec41470_3772_1_2007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_298 ec41470_3772_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1554 p ec41470_3772_1_39 ec41470_3772_1_128 (ec41470_3772_1_1154 p) (ec41470_3772_1_1953 p)

private theorem ec41470_3772_1_2008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) ec41470_3772_1_39 (ec41470_3772_1_1154 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1552 p ec41470_3772_1_39 ec41470_3772_1_128 (ec41470_3772_1_1154 p) (ec41470_3772_1_1953 p)

private theorem ec41470_3772_1_2010 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1218 ec41470_3772_1_220 ec41470_3772_1_137 ec41470_3772_1_350 ec41470_3772_1_496 (ec41470_3772_1_1226 ec41470_3772_1_128 ec41470_3772_1_252 (nat_lit 5865) (ec41470_3772_1_1219 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3772_1_1837)) (ec41470_3772_1_1231 ec41470_3772_1_71 ec41470_3772_1_430 (nat_lit 256) (ec41470_3772_1_1220 ec41470_3772_1_109 ec41470_3772_1_71 ec41470_3772_1_1017 ec41470_3772_1_1217))

private theorem ec41470_3772_1_2013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75557863725914323487984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75557863725914323487984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75557863725914323487984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)

private theorem ec41470_3772_1_2014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75557863725914323487984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75557863725914323487984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75557863725914323487984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)

private theorem ec41470_3772_1_2016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)

private theorem ec41470_3772_1_2017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75557863725914323487984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75557863725914323487984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75557863725914323487984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)

private theorem ec41470_3772_1_2018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_2015 p r)

private theorem ec41470_3772_1_2031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_844 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_220 ec41470_3772_1_844 ec41470_3772_1_350 ec41470_3772_1_496 (ec41470_3772_1_1257 p ec41470_3772_1_128 ec41470_3772_1_252 (nat_lit 5865) (ec41470_3772_1_1250 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1827 p))) (ec41470_3772_1_1256 p ec41470_3772_1_817 ec41470_3772_1_430 (nat_lit 256) (ec41470_3772_1_1251 p ec41470_3772_1_109 ec41470_3772_1_817 (ec41470_3772_1_600 p) (ec41470_3772_1_1245 p)))

private theorem ec41470_3772_1_2035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p)) ec41470_3772_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_301 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1605 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50176440)) (ec41470_3772_1_1998 p)

private theorem ec41470_3772_1_2052 :
    @LT.lt Real Real.instLT ec41470_3772_1_614 ec41470_3772_1_223 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec41470_3772_1_122 ec41470_3772_1_815 (Nat.add ec41470_3772_1_392 ec41470_3772_1_276) ec41470_3772_1_614 ec41470_3772_1_223 (Nat.mul (nat_lit 10) ec41470_3772_1_272) (Nat.mul (nat_lit 7) ec41470_3772_1_185) (ec41470_3772_1_925 ec41470_3772_1_587 ec41470_3772_1_272 (nat_lit 10) (ec41470_3772_1_902 ec41470_3772_1_49 ec41470_3772_1_587 ec41470_3772_1_345 ec41470_3772_1_907)) (ec41470_3772_1_921 ec41470_3772_1_128 ec41470_3772_1_185 (nat_lit 7) (ec41470_3772_1_912 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3772_1_1486)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_908 ec41470_3772_1_606 ec41470_3772_1_208 ec41470_3772_1_392 ec41470_3772_1_276 (ec41470_3772_1_921 ec41470_3772_1_587 ec41470_3772_1_248 (nat_lit 100) (ec41470_3772_1_912 ec41470_3772_1_49 ec41470_3772_1_587 ec41470_3772_1_345 ec41470_3772_1_907)) (ec41470_3772_1_925 ec41470_3772_1_128 ec41470_3772_1_190 (nat_lit 70) (ec41470_3772_1_902 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec41470_3772_1_1486)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

private theorem ec41470_3772_1_2054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 (ec41470_3772_1_1168 p)) ec41470_3772_1_1043 Bool.true → @LT.lt Real Real.instLT ec41470_3772_1_220 (ec41470_3772_1_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_259 (ec41470_3772_1_1168 p) ec41470_3772_1_1043 ec41470_3772_1_220 (ec41470_3772_1_315 p) ec41470_3772_1_375 ec41470_3772_1_479 (ec41470_3772_1_1256 p ec41470_3772_1_128 ec41470_3772_1_283 (nat_lit 5865) (ec41470_3772_1_1251 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1827 p))) (ec41470_3772_1_1257 p (ec41470_3772_1_180 p) ec41470_3772_1_364 (nat_lit 256) (ec41470_3772_1_1250 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1746 p))) (nat_lit 0) ((by decide +kernel))

private theorem ec41470_3772_1_2061 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec41470_3772_1_173 ec41470_3772_1_1148) ec41470_3772_1_1043 Bool.true → @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_844 :=
  ec41470_3772_1_259 ec41470_3772_1_1148 ec41470_3772_1_1043 ec41470_3772_1_220 ec41470_3772_1_844 ec41470_3772_1_375 ec41470_3772_1_479 (ec41470_3772_1_1231 ec41470_3772_1_128 ec41470_3772_1_283 (nat_lit 5865) (ec41470_3772_1_1220 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec41470_3772_1_1837)) (ec41470_3772_1_1226 ec41470_3772_1_817 ec41470_3772_1_364 (nat_lit 256) (ec41470_3772_1_1219 ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 ec41470_3772_1_1730)) (nat_lit 0) ((by decide +kernel))

private theorem ec41470_3772_1_2098 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec41470_3772_1_123 ec41470_3772_1_989 (Nat.add ec41470_3772_1_413 ec41470_3772_1_567) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 (nat_lit 0) (ec41470_3772_1_144 ec41470_3772_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec41470_3772_1_1094) (ec41470_3772_1_1081 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1094 ec41470_3772_1_413 ec41470_3772_1_567 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1094 ec41470_3772_1_250 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1094 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec41470_3772_1_1094) (ec41470_3772_1_1082 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3772_1_1630) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1094 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec41470_3772_1_128) ec41470_3772_1_797 ec41470_3772_1_255 ec41470_3772_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec41470_3772_1_1094 ec41470_3772_1_128 ec41470_3772_1_166 (nat_lit 10000000000) (ec41470_3772_1_1081 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec41470_3772_1_1630)) (ec41470_3772_1_1082 ec41470_3772_1_0 ec41470_3772_1_797 ec41470_3772_1_342 ec41470_3772_1_1085) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec41470_3772_1_797 ec41470_3772_1_128 Bool.false (nat_lit 10000000000) (nat_lit 0) ec41470_3772_1_696)))

private theorem ec41470_3772_1_2102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec41470_3772_1_797) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_117 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec41470_3772_1_797 (ec41470_3772_1_117 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec41470_3772_1_2098

private theorem ec41470_3772_1_2103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_797 (ec41470_3772_1_117 p) ec41470_3772_1_2098 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec41470_3772_1_2105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3772_1_117 p) ec41470_3772_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_520 p).1 (ec41470_3772_1_2103 p)

private theorem ec41470_3772_1_2106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_3 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) (ec41470_3772_1_3 p) (ec41470_3772_1_2103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec41470_3772_1_3 p) (ec41470_3772_1_117 p) (ec41470_3772_1_140 p))

private theorem ec41470_3772_1_2118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_781 (ec41470_3772_1_1943 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_781 (ec41470_3772_1_753 p) (ec41470_3772_1_1943 p r) (ec41470_3772_1_1964 p r)

private theorem ec41470_3772_1_2137 :
    @LT.lt Real Real.instLT ec41470_3772_1_210 ec41470_3772_1_139 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec41470_3772_1_189 ec41470_3772_1_956 (Nat.add ec41470_3772_1_640 ec41470_3772_1_684) ec41470_3772_1_210 ec41470_3772_1_139 (Nat.mul (nat_lit 69) ec41470_3772_1_286) (Nat.mul (nat_lit 100) ec41470_3772_1_471) (ec41470_3772_1_1066 ec41470_3772_1_128 ec41470_3772_1_286 (nat_lit 69) (ec41470_3772_1_1053 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3772_1_1778)) (ec41470_3772_1_1065 ec41470_3772_1_73 ec41470_3772_1_471 (nat_lit 100) (ec41470_3772_1_1061 ec41470_3772_1_116 ec41470_3772_1_73 ec41470_3772_1_806 ec41470_3772_1_1058)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1054 ec41470_3772_1_640 ec41470_3772_1_684 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1054 ec41470_3772_1_210 ec41470_3772_1_606 ec41470_3772_1_371 ec41470_3772_1_442 (ec41470_3772_1_1065 ec41470_3772_1_128 ec41470_3772_1_277 (nat_lit 69) (ec41470_3772_1_1061 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec41470_3772_1_1778)) (ec41470_3772_1_1066 ec41470_3772_1_587 ec41470_3772_1_347 (nat_lit 100) (ec41470_3772_1_1053 ec41470_3772_1_42 ec41470_3772_1_587 ec41470_3772_1_404 ec41470_3772_1_1604)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec41470_3772_1_1054 ec41470_3772_1_647 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1054 ec41470_3772_1_587 ec41470_3772_1_73 ec41470_3772_1_352 ec41470_3772_1_438 (ec41470_3772_1_1061 ec41470_3772_1_42 ec41470_3772_1_587 ec41470_3772_1_404 ec41470_3772_1_1604) (ec41470_3772_1_1053 ec41470_3772_1_116 ec41470_3772_1_73 ec41470_3772_1_806 ec41470_3772_1_1058) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))

private theorem ec41470_3772_1_2139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.mul (Nat.succ (nat_lit 255)) ec41470_3772_1_648) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_648 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_1235 p) ec41470_3772_1_817 (ec41470_3772_1_180 p) ec41470_3772_1_445 ec41470_3772_1_384 (ec41470_3772_1_1250 p ec41470_3772_1_109 ec41470_3772_1_817 (ec41470_3772_1_600 p) (ec41470_3772_1_1245 p)) (ec41470_3772_1_1251 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1746 p)) (ec41470_3772_1_2102 p))

private theorem ec41470_3772_1_2141 :
    @LT.lt Real Real.instLT ec41470_3772_1_231 ec41470_3772_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec41470_3772_1_172 ec41470_3772_1_951 (Nat.add ec41470_3772_1_685 ec41470_3772_1_739) ec41470_3772_1_231 ec41470_3772_1_127 (Nat.mul (nat_lit 20493) ec41470_3772_1_291) (Nat.mul (nat_lit 12800) ec41470_3772_1_458) (ec41470_3772_1_1069 ec41470_3772_1_128 ec41470_3772_1_291 (nat_lit 20493) (ec41470_3772_1_1056 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3772_1_1777)) (ec41470_3772_1_1067 ec41470_3772_1_69 ec41470_3772_1_458 (nat_lit 12800) (ec41470_3772_1_1060 ec41470_3772_1_94 ec41470_3772_1_69 ec41470_3772_1_809 ec41470_3772_1_1059)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_1050 ec41470_3772_1_685 ec41470_3772_1_739 Bool.true Bool.false (ec41470_3772_1_1068 ec41470_3772_1_650 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_1050 ec41470_3772_1_210 ec41470_3772_1_606 ec41470_3772_1_389 ec41470_3772_1_429 (ec41470_3772_1_1067 ec41470_3772_1_128 ec41470_3772_1_279 (nat_lit 69) (ec41470_3772_1_1060 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec41470_3772_1_1777)) (ec41470_3772_1_1069 ec41470_3772_1_587 ec41470_3772_1_386 (nat_lit 100) (ec41470_3772_1_1056 ec41470_3772_1_24 ec41470_3772_1_587 ec41470_3772_1_357 ec41470_3772_1_1603)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec41470_3772_1_1068 ec41470_3772_1_694 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec41470_3772_1_1050 ec41470_3772_1_615 ec41470_3772_1_129 ec41470_3772_1_466 ec41470_3772_1_515 (ec41470_3772_1_1067 ec41470_3772_1_587 ec41470_3772_1_348 (nat_lit 594) (ec41470_3772_1_1060 ec41470_3772_1_24 ec41470_3772_1_587 ec41470_3772_1_357 ec41470_3772_1_1603)) (ec41470_3772_1_1069 ec41470_3772_1_69 ec41470_3772_1_439 (nat_lit 256) (ec41470_3772_1_1056 ec41470_3772_1_94 ec41470_3772_1_69 ec41470_3772_1_809 ec41470_3772_1_1059)) ec41470_3772_1_421)))

private theorem ec41470_3772_1_2143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_651 (ec41470_3772_1_2004 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_651 ec41470_3772_1_72 (ec41470_3772_1_2004 p r) (ec41470_3772_1_2016 p r)

private theorem ec41470_3772_1_2147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_879 p).1 ((ec41470_3772_1_483 p).1 (ec41470_3772_1_2106 p)) ((ec41470_3772_1_482 p).1 (ec41470_3772_1_2106 p))

private theorem ec41470_3772_1_2148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_580 p) (ec41470_3772_1_579 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3772_1_579 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3772_1_879 p).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3772_1_2147 p)

private theorem ec41470_3772_1_2150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_755 (ec41470_3772_1_1931 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_755 ec41470_3772_1_62 (ec41470_3772_1_1931 p r) (ec41470_3772_1_2118 p r)

private theorem ec41470_3772_1_2156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_616 (ec41470_3772_1_1978 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_616 (ec41470_3772_1_1460 p r) (ec41470_3772_1_1978 p r) (ec41470_3772_1_2143 p r)

private theorem ec41470_3772_1_2160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec41470_3772_1_47 p r) (ec41470_3772_1_775 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3772_1_828 p r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_594 p) (ec41470_3772_1_47 p r) (ec41470_3772_1_2105 p) (ec41470_3772_1_70 p r)) ((ec41470_3772_1_746 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 260) ec41470_3772_1_88 (ec41470_3772_1_936 p) (Nat.add ec41470_3772_1_417 ec41470_3772_1_550) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_722 p) (nat_lit 0) (ec41470_3772_1_152 ec41470_3772_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_1006 p)) (ec41470_3772_1_998 p ec41470_3772_1_2 (ec41470_3772_1_722 p) (ec41470_3772_1_319 p) (ec41470_3772_1_1012 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1006 p) ec41470_3772_1_417 ec41470_3772_1_550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1006 p) ec41470_3772_1_247 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1006 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_117 p) (nat_lit 0) ec41470_3772_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1006 p)) (ec41470_3772_1_1000 p (nat_lit 1) (ec41470_3772_1_117 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec41470_3772_1_1564 p)) (ec41470_3772_1_2103 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1006 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec41470_3772_1_117 p)) (ec41470_3772_1_722 p) ec41470_3772_1_309 ec41470_3772_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1006 p) (ec41470_3772_1_117 p) ec41470_3772_1_174 (nat_lit 64) (ec41470_3772_1_998 p (nat_lit 1) (ec41470_3772_1_117 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) (ec41470_3772_1_1564 p))) (ec41470_3772_1_1000 p ec41470_3772_1_2 (ec41470_3772_1_722 p) (ec41470_3772_1_319 p) (ec41470_3772_1_1012 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3772_1_722 p) (ec41470_3772_1_117 p) Bool.false (nat_lit 64) (nat_lit 0) (ec41470_3772_1_715 p))))))

private theorem ec41470_3772_1_2161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_738 (ec41470_3772_1_1927 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_738 (ec41470_3772_1_118 p) (ec41470_3772_1_1927 p r) (ec41470_3772_1_2150 p r)

private theorem ec41470_3772_1_2162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (ec41470_3772_1_118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_738) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_738 (ec41470_3772_1_118 p) (ec41470_3772_1_1927 p r) (ec41470_3772_1_2150 p r)

private theorem ec41470_3772_1_2166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1462 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 32) ec41470_3772_1_95 (ec41470_3772_1_1739 p) (Nat.add ec41470_3772_1_400 ec41470_3772_1_555) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1462 p) (nat_lit 0) (ec41470_3772_1_138 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_1751 p)) (ec41470_3772_1_1750 p (nat_lit 1) (ec41470_3772_1_1462 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec41470_3772_1_1946 p)) (nat_lit 6) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1751 p) ec41470_3772_1_400 ec41470_3772_1_555 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1751 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1320 p) (nat_lit 0) ec41470_3772_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1751 p)) (ec41470_3772_1_1755 p ec41470_3772_1_31 (ec41470_3772_1_1320 p) (ec41470_3772_1_1482 p) (ec41470_3772_1_1752 p)) (ec41470_3772_1_1323 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1751 p) (ec41470_3772_1_1320 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec41470_3772_1_1462 p)) ec41470_3772_1_312 ec41470_3772_1_261 (ec41470_3772_1_1750 p ec41470_3772_1_31 (ec41470_3772_1_1320 p) (ec41470_3772_1_1482 p) (ec41470_3772_1_1752 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1751 p) (ec41470_3772_1_1462 p) ec41470_3772_1_160 (nat_lit 7) (ec41470_3772_1_1755 p (nat_lit 1) (ec41470_3772_1_1462 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec41470_3772_1_1946 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3772_1_1462 p) (ec41470_3772_1_1320 p) Bool.false (nat_lit 1) (nat_lit 6) (ec41470_3772_1_1536 p))))

private theorem ec41470_3772_1_2167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_695 (ec41470_3772_1_1920 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_695 ec41470_3772_1_71 (ec41470_3772_1_1920 p r) (ec41470_3772_1_2161 p r)

private theorem ec41470_3772_1_2168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_589 (ec41470_3772_1_1936 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_589 (ec41470_3772_1_1473 p) (ec41470_3772_1_1936 p r) (ec41470_3772_1_2156 p r)

private theorem ec41470_3772_1_2176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_679 (ec41470_3772_1_1898 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_679 (ec41470_3772_1_794 p) (ec41470_3772_1_1898 p r) (ec41470_3772_1_2167 p r)

private theorem ec41470_3772_1_2179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_574 (ec41470_3772_1_1926 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_574 (ec41470_3772_1_903 p r) (ec41470_3772_1_1926 p r) (ec41470_3772_1_2168 p r)

private theorem ec41470_3772_1_2180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_633 (ec41470_3772_1_1876 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_633 (ec41470_3772_1_92 p r) (ec41470_3772_1_1876 p r) (ec41470_3772_1_2176 p r)

private theorem ec41470_3772_1_2182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_533 (ec41470_3772_1_1907 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_533 (ec41470_3772_1_1092 p) (ec41470_3772_1_1907 p r) (ec41470_3772_1_2179 p r)

private theorem ec41470_3772_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_607 (ec41470_3772_1_1858 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_607 (ec41470_3772_1_598 p) (ec41470_3772_1_1858 p r) (ec41470_3772_1_2180 p r)

private theorem ec41470_3772_1_2186 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1031 (Nat.add ec41470_3772_1_773 ec41470_3772_1_1329) (Bool.or Bool.true Bool.true) :=
  ec41470_3772_1_1046 ec41470_3772_1_773 ec41470_3772_1_1329 Bool.true Bool.true (ec41470_3772_1_1042 ec41470_3772_1_725 Bool.true (nat_lit 12799) (ec41470_3772_1_1041 ec41470_3772_1_210 ec41470_3772_1_139 ec41470_3772_1_444 ec41470_3772_1_537 (ec41470_3772_1_1202 (nat_lit 69) ec41470_3772_1_1853) (ec41470_3772_1_1039 ec41470_3772_1_73 ec41470_3772_1_502 (nat_lit 100) (ec41470_3772_1_1022 ec41470_3772_1_99 ec41470_3772_1_73 ec41470_3772_1_577 ec41470_3772_1_1577)) ec41470_3772_1_2137)) (ec41470_3772_1_1046 ec41470_3772_1_800 ec41470_3772_1_990 Bool.true Bool.false (ec41470_3772_1_1042 ec41470_3772_1_766 Bool.true (nat_lit 99) (ec41470_3772_1_1041 ec41470_3772_1_231 ec41470_3772_1_132 ec41470_3772_1_437 ec41470_3772_1_554 (ec41470_3772_1_1202 (nat_lit 20493) ec41470_3772_1_1853) (ec41470_3772_1_1039 ec41470_3772_1_62 ec41470_3772_1_541 (nat_lit 1280) (ec41470_3772_1_1022 ec41470_3772_1_184 ec41470_3772_1_62 ec41470_3772_1_720 ec41470_3772_1_1021)) (ec41470_3772_1_274 ec41470_3772_1_718 (Nat.add ec41470_3772_1_688 ec41470_3772_1_712) ec41470_3772_1_231 ec41470_3772_1_132 ec41470_3772_1_402 (Nat.mul (nat_lit 1280) ec41470_3772_1_459) (ec41470_3772_1_875 ec41470_3772_1_128 ec41470_3772_1_305 (nat_lit 20493) (ec41470_3772_1_845 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3772_1_1627)) (ec41470_3772_1_866 ec41470_3772_1_62 ec41470_3772_1_459 (nat_lit 1280) (ec41470_3772_1_843 ec41470_3772_1_114 ec41470_3772_1_62 ec41470_3772_1_578 ec41470_3772_1_852)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_848 ec41470_3772_1_688 ec41470_3772_1_712 Bool.true Bool.false (ec41470_3772_1_872 ec41470_3772_1_653 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_848 ec41470_3772_1_231 ec41470_3772_1_127 ec41470_3772_1_373 ec41470_3772_1_426 (ec41470_3772_1_866 ec41470_3772_1_128 ec41470_3772_1_242 (nat_lit 20493) (ec41470_3772_1_843 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3772_1_1627)) (ec41470_3772_1_875 ec41470_3772_1_69 ec41470_3772_1_376 (nat_lit 12800) (ec41470_3772_1_845 ec41470_3772_1_51 ec41470_3772_1_69 ec41470_3772_1_336 ec41470_3772_1_1425)) ec41470_3772_1_2141)) (ec41470_3772_1_872 ec41470_3772_1_662 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_848 ec41470_3772_1_134 ec41470_3772_1_62 ec41470_3772_1_449 ec41470_3772_1_472 (ec41470_3772_1_866 ec41470_3772_1_69 ec41470_3772_1_406 (nat_lit 10) (ec41470_3772_1_843 ec41470_3772_1_51 ec41470_3772_1_69 ec41470_3772_1_336 ec41470_3772_1_1425)) (ec41470_3772_1_845 ec41470_3772_1_114 ec41470_3772_1_62 ec41470_3772_1_578 ec41470_3772_1_852) ec41470_3772_1_218)))))) (ec41470_3772_1_1042 ec41470_3772_1_965 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1031 ec41470_3772_1_390 ec41470_3772_1_71 ec41470_3772_1_792 ec41470_3772_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_3772_1_1031 ec41470_3772_1_135 ec41470_3772_1_62 ec41470_3772_1_535 ec41470_3772_1_528 (ec41470_3772_1_1037 ec41470_3772_1_73 ec41470_3772_1_492 (nat_lit 10) (ec41470_3772_1_1026 ec41470_3772_1_99 ec41470_3772_1_73 ec41470_3772_1_577 ec41470_3772_1_1577)) (ec41470_3772_1_1026 ec41470_3772_1_184 ec41470_3772_1_62 ec41470_3772_1_720 ec41470_3772_1_1021)) (ec41470_3772_1_1022 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1764) ec41470_3772_1_416)))

private theorem ec41470_3772_1_2187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1030 (Nat.add ec41470_3772_1_802 ec41470_3772_1_1303) (Bool.or Bool.true Bool.true) :=
  ec41470_3772_1_1044 ec41470_3772_1_802 ec41470_3772_1_1303 Bool.true Bool.true (ec41470_3772_1_1038 ec41470_3772_1_759 Bool.true (nat_lit 12799) (ec41470_3772_1_1045 ec41470_3772_1_210 ec41470_3772_1_139 ec41470_3772_1_444 ec41470_3772_1_571 (ec41470_3772_1_1210 (nat_lit 69) ec41470_3772_1_1852) (ec41470_3772_1_1040 ec41470_3772_1_73 ec41470_3772_1_541 (nat_lit 100) (ec41470_3772_1_1032 ec41470_3772_1_184 ec41470_3772_1_73 ec41470_3772_1_727 ec41470_3772_1_1029)) ec41470_3772_1_2137)) (ec41470_3772_1_1044 ec41470_3772_1_772 ec41470_3772_1_988 Bool.true Bool.false (ec41470_3772_1_1038 ec41470_3772_1_719 Bool.true (nat_lit 99) (ec41470_3772_1_1045 ec41470_3772_1_231 ec41470_3772_1_132 ec41470_3772_1_437 ec41470_3772_1_530 (ec41470_3772_1_1210 (nat_lit 20493) ec41470_3772_1_1852) (ec41470_3772_1_1040 ec41470_3772_1_62 ec41470_3772_1_502 (nat_lit 1280) (ec41470_3772_1_1032 ec41470_3772_1_99 ec41470_3772_1_62 ec41470_3772_1_577 ec41470_3772_1_1575)) (ec41470_3772_1_274 ec41470_3772_1_728 (Nat.add ec41470_3772_1_707 ec41470_3772_1_709) ec41470_3772_1_231 ec41470_3772_1_132 ec41470_3772_1_402 (Nat.mul (nat_lit 1280) ec41470_3772_1_406) (ec41470_3772_1_855 ec41470_3772_1_128 ec41470_3772_1_305 (nat_lit 20493) (ec41470_3772_1_842 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3772_1_1629)) (ec41470_3772_1_873 ec41470_3772_1_62 ec41470_3772_1_406 (nat_lit 1280) (ec41470_3772_1_849 ec41470_3772_1_51 ec41470_3772_1_62 ec41470_3772_1_336 ec41470_3772_1_1424)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec41470_3772_1_841 ec41470_3772_1_707 ec41470_3772_1_709 Bool.true Bool.false (ec41470_3772_1_854 ec41470_3772_1_664 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec41470_3772_1_841 ec41470_3772_1_231 ec41470_3772_1_127 ec41470_3772_1_373 ec41470_3772_1_512 (ec41470_3772_1_873 ec41470_3772_1_128 ec41470_3772_1_242 (nat_lit 20493) (ec41470_3772_1_849 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec41470_3772_1_1629)) (ec41470_3772_1_855 ec41470_3772_1_69 ec41470_3772_1_472 (nat_lit 12800) (ec41470_3772_1_842 ec41470_3772_1_114 ec41470_3772_1_69 ec41470_3772_1_582 ec41470_3772_1_846)) ec41470_3772_1_2141)) (ec41470_3772_1_854 ec41470_3772_1_677 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_841 ec41470_3772_1_134 ec41470_3772_1_62 ec41470_3772_1_499 ec41470_3772_1_376 (ec41470_3772_1_873 ec41470_3772_1_69 ec41470_3772_1_459 (nat_lit 10) (ec41470_3772_1_849 ec41470_3772_1_114 ec41470_3772_1_69 ec41470_3772_1_582 ec41470_3772_1_846)) (ec41470_3772_1_842 ec41470_3772_1_51 ec41470_3772_1_62 ec41470_3772_1_336 ec41470_3772_1_1424) ec41470_3772_1_218)))))) (ec41470_3772_1_1038 ec41470_3772_1_966 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec41470_3772_1_1030 ec41470_3772_1_390 ec41470_3772_1_71 ec41470_3772_1_791 ec41470_3772_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec41470_3772_1_1030 ec41470_3772_1_135 ec41470_3772_1_62 ec41470_3772_1_566 ec41470_3772_1_492 (ec41470_3772_1_1036 ec41470_3772_1_73 ec41470_3772_1_528 (nat_lit 10) (ec41470_3772_1_1025 ec41470_3772_1_184 ec41470_3772_1_73 ec41470_3772_1_727 ec41470_3772_1_1029)) (ec41470_3772_1_1025 ec41470_3772_1_99 ec41470_3772_1_62 ec41470_3772_1_577 ec41470_3772_1_1575)) (ec41470_3772_1_1032 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1763) ec41470_3772_1_416)))

private theorem ec41470_3772_1_2190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1108 p)) (Nat.mul (nat_lit 2) ec41470_3772_1_929) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 75557863725914323487984) ec41470_3772_1_665 (Nat.add (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec41470_3772_1_929) (ec41470_3772_1_687 ec41470_3772_1_574))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) s → @LE.le Real Real.instLE (ec41470_3772_1_903 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) (ec41470_3772_1_903 p r) (ec41470_3772_1_1108 p) (ec41470_3772_1_687 ec41470_3772_1_574) (Nat.mul (nat_lit 2) ec41470_3772_1_929) (ec41470_3772_1_2014 p r ec41470_3772_1_574 (ec41470_3772_1_903 p r) (ec41470_3772_1_1926 p r) (ec41470_3772_1_2168 p r))

private theorem ec41470_3772_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1092 p))) ec41470_3772_1_931 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2021 p r (ec41470_3772_1_1092 p) ec41470_3772_1_931 (ec41470_3772_1_2014 p r ec41470_3772_1_533 (ec41470_3772_1_1092 p) (ec41470_3772_1_1907 p r) (ec41470_3772_1_2179 p r))

private theorem ec41470_3772_1_2197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_3772_1_1092 p))) (Nat.mul (nat_lit 2) ec41470_3772_1_929) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2018 p r (ec41470_3772_1_1092 p) ec41470_3772_1_929 (nat_lit 2) (ec41470_3772_1_2017 p r ec41470_3772_1_533 (ec41470_3772_1_1092 p) (ec41470_3772_1_1907 p r) (ec41470_3772_1_2179 p r))

private theorem ec41470_3772_1_2205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_176 p) ec41470_3772_1_1184 → @Eq Real (ec41470_3772_1_598 p) (ec41470_3772_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1110 ec41470_3772_1_1184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r (ec41470_3772_1_598 p) (ec41470_3772_1_176 p) ec41470_3772_1_1110 ec41470_3772_1_1184 (ec41470_3772_1_1963 p r ec41470_3772_1_607 (ec41470_3772_1_598 p) (ec41470_3772_1_1858 p r) (ec41470_3772_1_2180 p r))

private theorem ec41470_3772_1_2210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 ec41470_3772_1_509) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r ec41470_3772_1_509 ec41470_3772_1_73 (ec41470_3772_1_1896 p r) (ec41470_3772_1_2182 p r)

private theorem ec41470_3772_1_2211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_509 (ec41470_3772_1_1896 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_509 ec41470_3772_1_73 (ec41470_3772_1_1896 p r) (ec41470_3772_1_2182 p r)

private theorem ec41470_3772_1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) ec41470_3772_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 ec41470_3772_1_509) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r ec41470_3772_1_509 ec41470_3772_1_73 (ec41470_3772_1_1896 p r) (ec41470_3772_1_2182 p r)

private theorem ec41470_3772_1_2216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (ec41470_3772_1_597 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_586) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_586 (ec41470_3772_1_597 p) (ec41470_3772_1_1838 p r) (ec41470_3772_1_2184 p r)

private theorem ec41470_3772_1_2217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_597 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_586) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_586 (ec41470_3772_1_597 p) (ec41470_3772_1_1838 p r) (ec41470_3772_1_2184 p r)

private theorem ec41470_3772_1_2218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_586 (ec41470_3772_1_1838 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_586 (ec41470_3772_1_597 p) (ec41470_3772_1_1838 p r) (ec41470_3772_1_2184 p r)

private theorem ec41470_3772_1_2220 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_137 :=
  ec41470_3772_1_354 ec41470_3772_1_900 (Nat.add ec41470_3772_1_773 ec41470_3772_1_1329) ec41470_3772_1_220 ec41470_3772_1_137 ec41470_3772_1_467 ec41470_3772_1_503 (ec41470_3772_1_1039 ec41470_3772_1_128 ec41470_3772_1_395 (nat_lit 5865) (ec41470_3772_1_1022 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3772_1_1818)) (ec41470_3772_1_1037 ec41470_3772_1_71 ec41470_3772_1_431 (nat_lit 256) (ec41470_3772_1_1026 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1764)) (nat_lit 499) ((by decide +kernel)) ec41470_3772_1_2186

private theorem ec41470_3772_1_2221 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_137 :=
  ec41470_3772_1_354 ec41470_3772_1_901 (Nat.add ec41470_3772_1_802 ec41470_3772_1_1303) ec41470_3772_1_220 ec41470_3772_1_137 ec41470_3772_1_467 ec41470_3772_1_503 (ec41470_3772_1_1040 ec41470_3772_1_128 ec41470_3772_1_395 (nat_lit 5865) (ec41470_3772_1_1032 (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec41470_3772_1_1817)) (ec41470_3772_1_1036 ec41470_3772_1_71 ec41470_3772_1_431 (nat_lit 256) (ec41470_3772_1_1025 ec41470_3772_1_7 ec41470_3772_1_71 ec41470_3772_1_338 ec41470_3772_1_1763)) (nat_lit 499) ((by decide +kernel)) ec41470_3772_1_2187

private theorem ec41470_3772_1_2225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_794 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_753 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1203 ec41470_3772_1_1149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1973 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_753 p)) (ec41470_3772_1_794 p) ec41470_3772_1_1203 ec41470_3772_1_1149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3772_1_1965 p r) (ec41470_3772_1_753 p) ec41470_3772_1_1203 (ec41470_3772_1_1966 p r ec41470_3772_1_781 (ec41470_3772_1_753 p) (ec41470_3772_1_1943 p r) (ec41470_3772_1_1964 p r))) (ec41470_3772_1_1966 p r ec41470_3772_1_679 (ec41470_3772_1_794 p) (ec41470_3772_1_1898 p r) (ec41470_3772_1_2167 p r))

private theorem ec41470_3772_1_2226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1203 ec41470_3772_1_1149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2225 p r (ec41470_3772_1_746 p).1

private theorem ec41470_3772_1_2230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (ec41470_3772_1_1301 p) ec41470_3772_1_813 → @Eq Real (ec41470_3772_1_1301 p) (ec41470_3772_1_1103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_931 ec41470_3772_1_813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2024 p r (ec41470_3772_1_1103 p) (ec41470_3772_1_1301 p) ec41470_3772_1_931 ec41470_3772_1_813 (ec41470_3772_1_2196 p r)

private theorem ec41470_3772_1_2233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_163 p) ec41470_3772_1_1196 → @Eq Real (ec41470_3772_1_597 p) (ec41470_3772_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1074 ec41470_3772_1_1196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r (ec41470_3772_1_597 p) (ec41470_3772_1_163 p) ec41470_3772_1_1074 ec41470_3772_1_1196 (ec41470_3772_1_2217 p r)

private theorem ec41470_3772_1_2234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_598 p) ec41470_3772_1_1116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_597 p) (ec41470_3772_1_598 p)) (Nat.add ec41470_3772_1_1083 ec41470_3772_1_1116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1975 p r (ec41470_3772_1_597 p) (ec41470_3772_1_598 p) ec41470_3772_1_1083 ec41470_3772_1_1116 (ec41470_3772_1_2216 p r)

private theorem ec41470_3772_1_2235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) ec41470_3772_1_587 ec41470_3772_1_756 → @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_889 ec41470_3772_1_756) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2023 p r ec41470_3772_1_73 ec41470_3772_1_587 ec41470_3772_1_889 ec41470_3772_1_756 (ec41470_3772_1_2210 p r)

private theorem ec41470_3772_1_2236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  ec41470_3772_1_2010 ec41470_3772_1_2220

private theorem ec41470_3772_1_2237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  ec41470_3772_1_2010 ec41470_3772_1_2221

private theorem ec41470_3772_1_2238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (ec41470_3772_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_575 (ec41470_3772_1_180 p) (ec41470_3772_1_1819 p r) (ec41470_3772_1_2218 p r)

private theorem ec41470_3772_1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_575 (ec41470_3772_1_180 p) (ec41470_3772_1_1819 p r) (ec41470_3772_1_2218 p r)

private theorem ec41470_3772_1_2240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_575 (ec41470_3772_1_1819 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_575 (ec41470_3772_1_180 p) (ec41470_3772_1_1819 p r) (ec41470_3772_1_2218 p r)

private theorem ec41470_3772_1_2241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  ec41470_3772_1_1515 ec41470_3772_1_2236

private theorem ec41470_3772_1_2242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  ec41470_3772_1_1515 ec41470_3772_1_2237

private theorem ec41470_3772_1_2246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_475 (ec41470_3772_1_1841 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_475 (ec41470_3772_1_1302 p r) (ec41470_3772_1_1841 p r) (ec41470_3772_1_2211 p r)

private theorem ec41470_3772_1_2247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1302 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 ec41470_3772_1_475) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r ec41470_3772_1_475 (ec41470_3772_1_1302 p r) (ec41470_3772_1_1841 p r) (ec41470_3772_1_2211 p r)

private theorem ec41470_3772_1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (ec41470_3772_1_1302 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 ec41470_3772_1_475) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r ec41470_3772_1_475 (ec41470_3772_1_1302 p r) (ec41470_3772_1_1841 p r) (ec41470_3772_1_2211 p r)

private theorem ec41470_3772_1_2249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT (ec41470_3772_1_1473 p) (ec41470_3772_1_1460 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_963 ec41470_3772_1_982) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2020 p r (ec41470_3772_1_1473 p) (ec41470_3772_1_1460 p r) ec41470_3772_1_963 ec41470_3772_1_982 (ec41470_3772_1_2017 p r ec41470_3772_1_589 (ec41470_3772_1_1473 p) (ec41470_3772_1_1936 p r) (ec41470_3772_1_2156 p r)) (ec41470_3772_1_2014 p r ec41470_3772_1_616 (ec41470_3772_1_1460 p r) (ec41470_3772_1_1978 p r) (ec41470_3772_1_2143 p r))

private theorem ec41470_3772_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1539) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1539 Bool.false (nat_lit 3199) (ec41470_3772_1_2226 p r)

private theorem ec41470_3772_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3772_1_180 p))) (Nat.mul (nat_lit 214) ec41470_3772_1_1051) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1967 p r (ec41470_3772_1_180 p) ec41470_3772_1_1051 (nat_lit 214) (ec41470_3772_1_2239 p r)

private theorem ec41470_3772_1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_66 ec41470_3772_1_874 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_66) (Nat.add ec41470_3772_1_1049 ec41470_3772_1_874) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1975 p r (ec41470_3772_1_180 p) ec41470_3772_1_66 ec41470_3772_1_1049 ec41470_3772_1_874 (ec41470_3772_1_2238 p r)

private theorem ec41470_3772_1_2259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  ec41470_3772_1_2241 ec41470_3772_1_1996

private theorem ec41470_3772_1_2260 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec41470_3772_1_1218 (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  ec41470_3772_1_2242 ec41470_3772_1_1996

private theorem ec41470_3772_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_545 (ec41470_3772_1_1795 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_545 (ec41470_3772_1_630 p) (ec41470_3772_1_1795 p r) (ec41470_3772_1_2240 p r)

private theorem ec41470_3772_1_2262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (ec41470_3772_1_630 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_545) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_545 (ec41470_3772_1_630 p) (ec41470_3772_1_1795 p r) (ec41470_3772_1_2240 p r)

private theorem ec41470_3772_1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_630 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_545) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_545 (ec41470_3772_1_630 p) (ec41470_3772_1_1795 p r) (ec41470_3772_1_2240 p r)

private theorem ec41470_3772_1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_903 p r)) ec41470_3772_1_940 → @Eq Real (ec41470_3772_1_1302 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_903 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_858 ec41470_3772_1_940) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2023 p r (ec41470_3772_1_1302 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_903 p r)) ec41470_3772_1_858 ec41470_3772_1_940 (ec41470_3772_1_2247 p r)

private theorem ec41470_3772_1_2266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1338 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 ec41470_3772_1_334) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r ec41470_3772_1_334 (ec41470_3772_1_1338 p r) (ec41470_3772_1_1772 p) (ec41470_3772_1_2246 p r)

private theorem ec41470_3772_1_2267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (ec41470_3772_1_1338 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 ec41470_3772_1_334) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r ec41470_3772_1_334 (ec41470_3772_1_1338 p r) (ec41470_3772_1_1772 p) (ec41470_3772_1_2246 p r)

private theorem ec41470_3772_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_334 (ec41470_3772_1_1772 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_334 (ec41470_3772_1_1338 p r) (ec41470_3772_1_1772 p) (ec41470_3772_1_2246 p r)

private theorem ec41470_3772_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_630 p) ec41470_3772_1_1034 → @Eq Real (ec41470_3772_1_630 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3772_1_180 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1073 ec41470_3772_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1973 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3772_1_180 p)) (ec41470_3772_1_630 p) ec41470_3772_1_1073 ec41470_3772_1_1034 (ec41470_3772_1_2256 p r)

private theorem ec41470_3772_1_2272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_92 p r) ec41470_3772_1_1135 → @LE.le Real Real.instLE (ec41470_3772_1_630 p) (ec41470_3772_1_92 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1033 ec41470_3772_1_1135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1971 p r (ec41470_3772_1_630 p) (ec41470_3772_1_92 p r) ec41470_3772_1_1033 ec41470_3772_1_1135 (ec41470_3772_1_2263 p r)

private theorem ec41470_3772_1_2273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (ec41470_3772_1_934 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_497 (ec41470_3772_1_934 p r) (ec41470_3772_1_1715 p) (ec41470_3772_1_2261 p r)

private theorem ec41470_3772_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_497 (ec41470_3772_1_1715 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_497 (ec41470_3772_1_934 p r) (ec41470_3772_1_1715 p) (ec41470_3772_1_2261 p r)

private theorem ec41470_3772_1_2275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_934 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_497 (ec41470_3772_1_934 p r) (ec41470_3772_1_1715 p) (ec41470_3772_1_2261 p r)

private theorem ec41470_3772_1_2276 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_844 :=
  ec41470_3772_1_2061 ec41470_3772_1_2259

private theorem ec41470_3772_1_2277 :
    @LT.lt Real Real.instLT ec41470_3772_1_220 ec41470_3772_1_844 :=
  ec41470_3772_1_2061 ec41470_3772_1_2260

private theorem ec41470_3772_1_2283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) ec41470_3772_1_73 ec41470_3772_1_896 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1338 p r) ec41470_3772_1_73) (Nat.add ec41470_3772_1_840 ec41470_3772_1_896) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_2015 p r) (ec41470_3772_1_1338 p r) ec41470_3772_1_73 ec41470_3772_1_840 ec41470_3772_1_896 (ec41470_3772_1_2267 p r)

private theorem ec41470_3772_1_2284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 ec41470_3772_1_297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r ec41470_3772_1_297 (ec41470_3772_1_1301 p) (ec41470_3772_1_1548 p) (ec41470_3772_1_2268 p r)

private theorem ec41470_3772_1_2285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_297 (ec41470_3772_1_1548 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_297 (ec41470_3772_1_1301 p) (ec41470_3772_1_1548 p) (ec41470_3772_1_2268 p r)

private theorem ec41470_3772_1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (ec41470_3772_1_1301 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 ec41470_3772_1_297) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r ec41470_3772_1_297 (ec41470_3772_1_1301 p) (ec41470_3772_1_1548 p) (ec41470_3772_1_2268 p r)

private theorem ec41470_3772_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (ec41470_3772_1_1302 p r) ec41470_3772_1_878 → @Eq Real (ec41470_3772_1_1338 p r) (ec41470_3772_1_1302 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_837 ec41470_3772_1_878) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2023 p r (ec41470_3772_1_1338 p r) (ec41470_3772_1_1302 p r) ec41470_3772_1_837 ec41470_3772_1_878 (ec41470_3772_1_2266 p r)

private theorem ec41470_3772_1_2292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_473) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_473 (ec41470_3772_1_1113 p) ec41470_3772_1_1499 (ec41470_3772_1_2274 p r)

private theorem ec41470_3772_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (ec41470_3772_1_1113 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_473) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_473 (ec41470_3772_1_1113 p) ec41470_3772_1_1499 (ec41470_3772_1_2274 p r)

private theorem ec41470_3772_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_473 ec41470_3772_1_1499 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_473 (ec41470_3772_1_1113 p) ec41470_3772_1_1499 (ec41470_3772_1_2274 p r)

private theorem ec41470_3772_1_2295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_1293 p) ec41470_3772_1_1372 → @LE.le Real Real.instLE (ec41470_3772_1_934 p r) (ec41470_3772_1_1293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1001 ec41470_3772_1_1372) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1971 p r (ec41470_3772_1_934 p r) (ec41470_3772_1_1293 p) ec41470_3772_1_1001 ec41470_3772_1_1372 (ec41470_3772_1_2275 p r)

private theorem ec41470_3772_1_2299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_350 ec41470_3772_1_496) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2031 p ec41470_3772_1_2276

private theorem ec41470_3772_1_2301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) ec41470_3772_1_689 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1527 p (ec41470_3772_1_2299 p)

private theorem ec41470_3772_1_2303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1242 p) (Nat.add ec41470_3772_1_350 ec41470_3772_1_474) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1242 p) ec41470_3772_1_220 ec41470_3772_1_844 ec41470_3772_1_350 ec41470_3772_1_474 (ec41470_3772_1_1259 p ec41470_3772_1_128 ec41470_3772_1_252 (nat_lit 5865) (ec41470_3772_1_1253 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1842 p))) (ec41470_3772_1_1258 p ec41470_3772_1_817 ec41470_3772_1_384 (nat_lit 256) (ec41470_3772_1_1247 p ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 (ec41470_3772_1_1747 p))) ec41470_3772_1_2277

private theorem ec41470_3772_1_2306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1242 p) ec41470_3772_1_683 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1242 p) (Nat.add ec41470_3772_1_636 ec41470_3772_1_683) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1242 p) ec41470_3772_1_636 ec41470_3772_1_683 Bool.true Bool.false (ec41470_3772_1_2303 p)

private theorem ec41470_3772_1_2310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (ec41470_3772_1_1336 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 ec41470_3772_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r ec41470_3772_1_182 (ec41470_3772_1_1336 p) ec41470_3772_1_955 (ec41470_3772_1_2285 p r)

private theorem ec41470_3772_1_2311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_182 ec41470_3772_1_955 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_182 (ec41470_3772_1_1336 p) ec41470_3772_1_955 (ec41470_3772_1_2285 p r)

private theorem ec41470_3772_1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_1336 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 ec41470_3772_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r ec41470_3772_1_182 (ec41470_3772_1_1336 p) ec41470_3772_1_955 (ec41470_3772_1_2285 p r)

private theorem ec41470_3772_1_2313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_396 ec41470_3772_1_1430 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_396 ec41470_3772_1_69 ec41470_3772_1_1430 (ec41470_3772_1_2294 p r)

private theorem ec41470_3772_1_2314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_396 ec41470_3772_1_69 ec41470_3772_1_1430 (ec41470_3772_1_2294 p r)

private theorem ec41470_3772_1_2315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_396 ec41470_3772_1_69 ec41470_3772_1_1430 (ec41470_3772_1_2294 p r)

private theorem ec41470_3772_1_2320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (ec41470_3772_1_1336 p) ec41470_3772_1_786 → @Eq Real (ec41470_3772_1_1336 p) (ec41470_3772_1_1301 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_808 ec41470_3772_1_786) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2024 p r (ec41470_3772_1_1301 p) (ec41470_3772_1_1336 p) ec41470_3772_1_808 ec41470_3772_1_786 (ec41470_3772_1_2284 p r)

private theorem ec41470_3772_1_2321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_612 ec41470_3772_1_922 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1113 p) ec41470_3772_1_612) (Nat.add ec41470_3772_1_986 ec41470_3772_1_922) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1975 p r (ec41470_3772_1_1113 p) ec41470_3772_1_612 ec41470_3772_1_986 ec41470_3772_1_922 (ec41470_3772_1_2293 p r)

private theorem ec41470_3772_1_2322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_916 p) ec41470_3772_1_1478 → @Eq Real (ec41470_3772_1_1113 p) (ec41470_3772_1_916 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_977 ec41470_3772_1_1478) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r (ec41470_3772_1_1113 p) (ec41470_3772_1_916 p) ec41470_3772_1_977 ec41470_3772_1_1478 (ec41470_3772_1_2292 p r)

private theorem ec41470_3772_1_2327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_598 p) (ec41470_3772_1_176 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1110 ec41470_3772_1_1184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2205 p r (ec41470_3772_1_1991 p r (nat_lit 200) (ec41470_3772_1_2162 p r))

private theorem ec41470_3772_1_2328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1110 ec41470_3772_1_1184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2327 p r (ec41470_3772_1_489 p)

private theorem ec41470_3772_1_2330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_69) (Nat.mul (nat_lit 256) ec41470_3772_1_969) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1969 p r ec41470_3772_1_69 ec41470_3772_1_969 (nat_lit 256) (ec41470_3772_1_2315 p r)

private theorem ec41470_3772_1_2331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3772_1_69)) (Nat.mul (nat_lit 10) ec41470_3772_1_967) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1967 p r ec41470_3772_1_69 ec41470_3772_1_967 (nat_lit 10) (ec41470_3772_1_2314 p r)

private theorem ec41470_3772_1_2332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_285) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_285 ec41470_3772_1_73 ec41470_3772_1_1358 (ec41470_3772_1_2313 p r)

private theorem ec41470_3772_1_2333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_285 ec41470_3772_1_1358 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_285 ec41470_3772_1_73 ec41470_3772_1_1358 (ec41470_3772_1_2313 p r)

private theorem ec41470_3772_1_2334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_285) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_285 ec41470_3772_1_73 ec41470_3772_1_1358 (ec41470_3772_1_2313 p r)

private theorem ec41470_3772_1_2335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_587) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 ec41470_3772_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r ec41470_3772_1_102 ec41470_3772_1_587 ec41470_3772_1_576 (ec41470_3772_1_2311 p r)

private theorem ec41470_3772_1_2336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) ec41470_3772_1_587 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 ec41470_3772_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r ec41470_3772_1_102 ec41470_3772_1_587 ec41470_3772_1_576 (ec41470_3772_1_2311 p r)

private theorem ec41470_3772_1_2337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_102 ec41470_3772_1_576 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_102 ec41470_3772_1_587 ec41470_3772_1_576 (ec41470_3772_1_2311 p r)

private theorem ec41470_3772_1_2339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_72) ec41470_3772_1_1013 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1336 p) ec41470_3772_1_72)) (Nat.add ec41470_3772_1_780 ec41470_3772_1_1013) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3772_1_2015 p r) (ec41470_3772_1_1336 p) ec41470_3772_1_72 ec41470_3772_1_780 ec41470_3772_1_1013 (ec41470_3772_1_2312 p r)

private theorem ec41470_3772_1_2340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_92 p r) (ec41470_3772_1_794 p))) (Nat.add ec41470_3772_1_1119 ec41470_3772_1_1144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1974 p r (ec41470_3772_1_92 p r) (ec41470_3772_1_794 p) ec41470_3772_1_1119 ec41470_3772_1_1144 (ec41470_3772_1_1963 p r ec41470_3772_1_633 (ec41470_3772_1_92 p r) (ec41470_3772_1_1876 p r) (ec41470_3772_1_2176 p r)) (ec41470_3772_1_1963 p r ec41470_3772_1_679 (ec41470_3772_1_794 p) (ec41470_3772_1_1898 p r) (ec41470_3772_1_2167 p r))

private theorem ec41470_3772_1_2346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1520) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1520 Bool.false (nat_lit 3199) (ec41470_3772_1_2328 p r)

private theorem ec41470_3772_1_2352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec41470_3772_1_73)) (Nat.mul (nat_lit 10) ec41470_3772_1_947) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1967 p r ec41470_3772_1_73 ec41470_3772_1_947 (nat_lit 10) (ec41470_3772_1_2334 p r)

private theorem ec41470_3772_1_2353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) (Nat.mul (nat_lit 6) ec41470_3772_1_946) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1969 p r ec41470_3772_1_73 ec41470_3772_1_946 (nat_lit 6) (ec41470_3772_1_2332 p r)

private theorem ec41470_3772_1_2354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_62 ec41470_3772_1_1183 → @Eq Real ec41470_3772_1_62 ec41470_3772_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_976 ec41470_3772_1_1183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1973 p r ec41470_3772_1_134 ec41470_3772_1_62 ec41470_3772_1_976 ec41470_3772_1_1183 (ec41470_3772_1_2331 p r)

private theorem ec41470_3772_1_2355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_597 p) (ec41470_3772_1_163 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1074 ec41470_3772_1_1196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2233 p r (ec41470_3772_1_1991 p r (nat_lit 11) (ec41470_3772_1_2162 p r))

private theorem ec41470_3772_1_2356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_817) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_156 ec41470_3772_1_817 ec41470_3772_1_953 (ec41470_3772_1_2333 p r)

private theorem ec41470_3772_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_156 ec41470_3772_1_953 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_156 ec41470_3772_1_817 ec41470_3772_1_953 (ec41470_3772_1_2333 p r)

private theorem ec41470_3772_1_2358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_817 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_156) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_156 ec41470_3772_1_817 ec41470_3772_1_953 (ec41470_3772_1_2333 p r)

private theorem ec41470_3772_1_2359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1074 ec41470_3772_1_1196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2355 p r (ec41470_3772_1_488 p)

private theorem ec41470_3772_1_2360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1235 p) (Nat.add ec41470_3772_1_668 ec41470_3772_1_689) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2301 p (ec41470_3772_1_2139 p)

private theorem ec41470_3772_1_2362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r) ec41470_3772_1_58 ec41470_3772_1_282 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2013 p r ec41470_3772_1_58 ec41470_3772_1_128 ec41470_3772_1_282 (ec41470_3772_1_2337 p r)

private theorem ec41470_3772_1_2363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) ec41470_3772_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 ec41470_3772_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r ec41470_3772_1_58 ec41470_3772_1_128 ec41470_3772_1_282 (ec41470_3772_1_2337 p r)

private theorem ec41470_3772_1_2364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 ec41470_3772_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r ec41470_3772_1_58 ec41470_3772_1_128 ec41470_3772_1_282 (ec41470_3772_1_2337 p r)

private theorem ec41470_3772_1_2365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_118 p) (ec41470_3772_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1169 ec41470_3772_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r (ec41470_3772_1_118 p) (ec41470_3772_1_180 p) ec41470_3772_1_1169 ec41470_3772_1_1049 (ec41470_3772_1_1963 p r ec41470_3772_1_738 (ec41470_3772_1_118 p) (ec41470_3772_1_1927 p r) (ec41470_3772_1_2150 p r)) (ec41470_3772_1_2238 p r)

private theorem ec41470_3772_1_2366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1169 ec41470_3772_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2365 p r (ec41470_3772_1_522 p)

private theorem ec41470_3772_1_2367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3772_1_587)) (Nat.mul (nat_lit 100) ec41470_3772_1_750) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2018 p r ec41470_3772_1_587 ec41470_3772_1_750 (nat_lit 100) (ec41470_3772_1_2335 p r)

private theorem ec41470_3772_1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec41470_3772_1_587) (Nat.mul (nat_lit 719) ec41470_3772_1_756) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2025 p r ec41470_3772_1_587 ec41470_3772_1_756 (nat_lit 719) (ec41470_3772_1_2336 p r)

private theorem ec41470_3772_1_2369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1242 p) (Nat.add ec41470_3772_1_636 ec41470_3772_1_683) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2306 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1242 p) ec41470_3772_1_646 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_1242 p) ec41470_3772_1_817 (ec41470_3772_1_180 p) ec41470_3772_1_364 ec41470_3772_1_430 (ec41470_3772_1_1253 p ec41470_3772_1_12 ec41470_3772_1_817 ec41470_3772_1_332 (ec41470_3772_1_1747 p)) (ec41470_3772_1_1247 p ec41470_3772_1_109 (ec41470_3772_1_180 p) ec41470_3772_1_1017 (ec41470_3772_1_1246 p)) (ec41470_3772_1_2102 p)))

private theorem ec41470_3772_1_2370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_934 p r) ec41470_3772_1_1011 → @Eq Real (ec41470_3772_1_934 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_92 p r) (ec41470_3772_1_794 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1503 ec41470_3772_1_1011) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1973 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_92 p r) (ec41470_3772_1_794 p)) (ec41470_3772_1_934 p r) ec41470_3772_1_1503 ec41470_3772_1_1011 (ec41470_3772_1_2340 p r)

private theorem ec41470_3772_1_2373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_587 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_124 ec41470_3772_1_587 ec41470_3772_1_581 (ec41470_3772_1_2357 p r)

private theorem ec41470_3772_1_2374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_124 ec41470_3772_1_581 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_124 ec41470_3772_1_587 ec41470_3772_1_581 (ec41470_3772_1_2357 p r)

private theorem ec41470_3772_1_2375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_587) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_124 ec41470_3772_1_587 ec41470_3772_1_581 (ec41470_3772_1_2357 p r)

private theorem ec41470_3772_1_2376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1543 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1530 ec41470_3772_1_1543) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1530 ec41470_3772_1_1543 Bool.false Bool.false (ec41470_3772_1_2346 p r)

private theorem ec41470_3772_1_2377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_62) ec41470_3772_1_1193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_135 ec41470_3772_1_62)) (Nat.add ec41470_3772_1_972 ec41470_3772_1_1193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1974 p r ec41470_3772_1_135 ec41470_3772_1_62 ec41470_3772_1_972 ec41470_3772_1_1193 (ec41470_3772_1_2352 p r)

private theorem ec41470_3772_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1511) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1511 Bool.false (nat_lit 3199) (ec41470_3772_1_2359 p r)

private theorem ec41470_3772_1_2379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (ec41470_3772_1_180 p) ec41470_3772_1_1049 → @LE.le Real Real.instLE ec41470_3772_1_817 (ec41470_3772_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_923 ec41470_3772_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1971 p r ec41470_3772_1_817 (ec41470_3772_1_180 p) ec41470_3772_1_923 ec41470_3772_1_1049 (ec41470_3772_1_2356 p r)

private theorem ec41470_3772_1_2382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 675199)) ec41470_3772_1_1495) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1495 Bool.false (nat_lit 675199) (ec41470_3772_1_2366 p r)

private theorem ec41470_3772_1_2383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) ec41470_3772_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_665 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2014 p r (nat_lit 1) ec41470_3772_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75557863725914323487984)) (ec41470_3772_1_2362 p r)

private theorem ec41470_3772_1_2384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_665 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2017 p r (nat_lit 1) ec41470_3772_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75557863725914323487984)) (ec41470_3772_1_2362 p r)

private theorem ec41470_3772_1_2385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_220 (ec41470_3772_1_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2054 p (ec41470_3772_1_2360 p)

private theorem ec41470_3772_1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec41470_3772_1_128)) (Nat.mul (nat_lit 18446744073709551616) ec41470_3772_1_736) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2018 p r ec41470_3772_1_128 ec41470_3772_1_736 (nat_lit 18446744073709551616) (ec41470_3772_1_2364 p r)

private theorem ec41470_3772_1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3772_1_128) (Nat.mul (nat_lit 70) ec41470_3772_1_729) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2025 p r ec41470_3772_1_128 ec41470_3772_1_729 (nat_lit 70) (ec41470_3772_1_2363 p r)

private theorem ec41470_3772_1_2393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) ec41470_3772_1_208 ec41470_3772_1_744 → @LT.lt Real Real.instLT ec41470_3772_1_606 ec41470_3772_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_787 ec41470_3772_1_744) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2020 p r ec41470_3772_1_606 ec41470_3772_1_208 ec41470_3772_1_787 ec41470_3772_1_744 (ec41470_3772_1_2367 p r)

private theorem ec41470_3772_1_2394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_220 (ec41470_3772_1_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_259 (ec41470_3772_1_1167 p) ec41470_3772_1_1018 ec41470_3772_1_220 (ec41470_3772_1_315 p) ec41470_3772_1_375 ec41470_3772_1_495 (ec41470_3772_1_1258 p ec41470_3772_1_128 ec41470_3772_1_283 (nat_lit 5865) (ec41470_3772_1_1247 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1842 p))) (ec41470_3772_1_1259 p (ec41470_3772_1_180 p) ec41470_3772_1_445 (nat_lit 256) (ec41470_3772_1_1253 p ec41470_3772_1_109 (ec41470_3772_1_180 p) ec41470_3772_1_1017 (ec41470_3772_1_1246 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_2369 p)

private theorem ec41470_3772_1_2395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 ec41470_3772_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r ec41470_3772_1_50 ec41470_3772_1_66 ec41470_3772_1_401 (ec41470_3772_1_2374 p r)

private theorem ec41470_3772_1_2396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 ec41470_3772_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r ec41470_3772_1_50 ec41470_3772_1_66 ec41470_3772_1_401 (ec41470_3772_1_2374 p r)

private theorem ec41470_3772_1_2397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) ec41470_3772_1_50 ec41470_3772_1_401 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1962 p r ec41470_3772_1_50 ec41470_3772_1_66 ec41470_3772_1_401 (ec41470_3772_1_2374 p r)

private theorem ec41470_3772_1_2398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec41470_3772_1_587) (Nat.mul (nat_lit 1) ec41470_3772_1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1987 p r (nat_lit 1) (ec41470_3772_1_2373 p r)

private theorem ec41470_3772_1_2399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3772_1_587) (Nat.mul (nat_lit 100) ec41470_3772_1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1987 p r (nat_lit 100) (ec41470_3772_1_2373 p r)

private theorem ec41470_3772_1_2400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec41470_3772_1_587)) (Nat.mul (nat_lit 594) ec41470_3772_1_882) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1967 p r ec41470_3772_1_587 ec41470_3772_1_882 (nat_lit 594) (ec41470_3772_1_2375 p r)

private theorem ec41470_3772_1_2401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_73 ec41470_3772_1_946 → @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_882 ec41470_3772_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1973 p r ec41470_3772_1_587 ec41470_3772_1_73 ec41470_3772_1_882 ec41470_3772_1_946 (ec41470_3772_1_2375 p r)

private theorem ec41470_3772_1_2406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_899 p) (Nat.add ec41470_3772_1_350 ec41470_3772_1_474) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_899 p) ec41470_3772_1_220 (ec41470_3772_1_315 p) ec41470_3772_1_350 ec41470_3772_1_474 (ec41470_3772_1_930 p ec41470_3772_1_128 ec41470_3772_1_252 (nat_lit 5865) (ec41470_3772_1_909 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1687 p))) (ec41470_3772_1_914 p (ec41470_3772_1_180 p) ec41470_3772_1_384 (nat_lit 256) (ec41470_3772_1_910 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1477 p))) (ec41470_3772_1_2385 p)

private theorem ec41470_3772_1_2407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_899 p) ec41470_3772_1_683 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_899 p) (Nat.add ec41470_3772_1_636 ec41470_3772_1_683) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_899 p) ec41470_3772_1_636 ec41470_3772_1_683 Bool.true Bool.false (ec41470_3772_1_2406 p)

private theorem ec41470_3772_1_2411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1525 ec41470_3772_1_1809) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1525 ec41470_3772_1_1809 Bool.false Bool.false (ec41470_3772_1_2378 p r)

private theorem ec41470_3772_1_2414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add (nat_lit 0) ec41470_3772_1_729) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2020 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_2015 p r)) (ec41470_3772_1_2363 p r)

private theorem ec41470_3772_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_63)) ec41470_3772_1_702 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2021 p r ec41470_3772_1_63 ec41470_3772_1_702 (ec41470_3772_1_2383 p r)

private theorem ec41470_3772_1_2416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add (nat_lit 0) ec41470_3772_1_729) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2414 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3772_1_2417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec41470_3772_1_63)) (Nat.mul (nat_lit 256) ec41470_3772_1_703) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2018 p r ec41470_3772_1_63 ec41470_3772_1_703 (nat_lit 256) (ec41470_3772_1_2384 p r)

private theorem ec41470_3772_1_2419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1336 p) ec41470_3772_1_72)) (Nat.add ec41470_3772_1_780 ec41470_3772_1_1013) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2339 p r (ec41470_3772_1_2017 p r ec41470_3772_1_651 ec41470_3772_1_72 (ec41470_3772_1_2004 p r) (ec41470_3772_1_2016 p r))

private theorem ec41470_3772_1_2423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3772_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3772_1_811 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1963 p r (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7441876)) (ec41470_3772_1_2397 p r)

private theorem ec41470_3772_1_2424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r)) ec41470_3772_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3772_1_811 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1966 p r (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7441876)) (ec41470_3772_1_2397 p r)

private theorem ec41470_3772_1_2425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (ec41470_3772_1_1319 p) ec41470_3772_1_808 → @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_1319 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_743 ec41470_3772_1_808) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2020 p r ec41470_3772_1_214 (ec41470_3772_1_1319 p) ec41470_3772_1_743 ec41470_3772_1_808 (ec41470_3772_1_2387 p r)

private theorem ec41470_3772_1_2430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_899 p) (Nat.add ec41470_3772_1_636 ec41470_3772_1_683) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2407 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_899 p) ec41470_3772_1_646 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_899 p) (ec41470_3772_1_180 p) (ec41470_3772_1_118 p) ec41470_3772_1_364 ec41470_3772_1_430 (ec41470_3772_1_909 p ec41470_3772_1_12 (ec41470_3772_1_180 p) ec41470_3772_1_332 (ec41470_3772_1_1477 p)) (ec41470_3772_1_910 p ec41470_3772_1_109 (ec41470_3772_1_118 p) (ec41470_3772_1_600 p) (ec41470_3772_1_906 p)) (ec41470_3772_1_522 p)))

private theorem ec41470_3772_1_2431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) ec41470_3772_1_959 → @Eq Real ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_877 ec41470_3772_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) ec41470_3772_1_877 ec41470_3772_1_959 (ec41470_3772_1_2395 p r)

private theorem ec41470_3772_1_2434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_129 ec41470_3772_1_980 → @LE.le Real Real.instLE ec41470_3772_1_615 ec41470_3772_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_927 ec41470_3772_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1971 p r ec41470_3772_1_615 ec41470_3772_1_129 ec41470_3772_1_927 ec41470_3772_1_980 (ec41470_3772_1_2400 p r)

private theorem ec41470_3772_1_2440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_220 (ec41470_3772_1_197 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_259 (ec41470_3772_1_788 p) ec41470_3772_1_1018 ec41470_3772_1_220 (ec41470_3772_1_197 p) ec41470_3772_1_375 ec41470_3772_1_495 (ec41470_3772_1_914 p ec41470_3772_1_128 ec41470_3772_1_283 (nat_lit 5865) (ec41470_3772_1_910 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec41470_3772_1_1687 p))) (ec41470_3772_1_930 p (ec41470_3772_1_118 p) ec41470_3772_1_445 (nat_lit 256) (ec41470_3772_1_909 p ec41470_3772_1_109 (ec41470_3772_1_118 p) (ec41470_3772_1_600 p) (ec41470_3772_1_906 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_2430 p)

private theorem ec41470_3772_1_2443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec41470_3772_1_128)) (Nat.mul (nat_lit 69) ec41470_3772_1_836) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1967 p r ec41470_3772_1_128 ec41470_3772_1_836 (nat_lit 69) (ec41470_3772_1_2423 p r)

private theorem ec41470_3772_1_2444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 75557863725914323487984) ec41470_3772_1_665 (Nat.add (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec41470_3772_1_929) (ec41470_3772_1_687 ec41470_3772_1_574))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) s → @LE.le Real Real.instLE (ec41470_3772_1_903 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2190 p r (ec41470_3772_1_2197 p r)

private theorem ec41470_3772_1_2445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 75557863725914323487984) ec41470_3772_1_665 (Nat.add (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) (Nat.mul (Nat.succ (nat_lit 1023)) (Nat.add (Nat.mul (nat_lit 2) ec41470_3772_1_929) (ec41470_3772_1_687 ec41470_3772_1_574))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) s → @LE.le Real Real.instLE (ec41470_3772_1_903 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2444 p r (nat_lit 1023)

private theorem ec41470_3772_1_2446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) s → @LE.le Real Real.instLE (ec41470_3772_1_903 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2445 p r ((by decide +kernel))

private theorem ec41470_3772_1_2447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75557863725914323487984) ec41470_3772_1_665 (ec41470_3772_1_2009 p r)) (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) Bool.true → @LE.le Real Real.instLE (ec41470_3772_1_903 p r) (ec41470_3772_1_1108 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2446 p r Bool.true

private theorem ec41470_3772_1_2449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 18889465931478580852053)) ec41470_3772_1_762) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_762 Bool.true (nat_lit 18889465931478580852053) (ec41470_3772_1_2416 p r)

private theorem ec41470_3772_1_2450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) ec41470_3772_1_72 ec41470_3772_1_999 → @Eq Real ec41470_3772_1_72 ec41470_3772_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_702 ec41470_3772_1_999) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2024 p r ec41470_3772_1_96 ec41470_3772_1_72 ec41470_3772_1_702 ec41470_3772_1_999 (ec41470_3772_1_2415 p r)

private theorem ec41470_3772_1_2451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) ec41470_3772_1_604 ec41470_3772_1_784 → @LE.le Real Real.instLE ec41470_3772_1_126 ec41470_3772_1_604 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_735 ec41470_3772_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_2015 p r) ec41470_3772_1_126 ec41470_3772_1_604 ec41470_3772_1_735 ec41470_3772_1_784 (ec41470_3772_1_2417 p r)

private theorem ec41470_3772_1_2452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (ec41470_3772_1_1473 p) ec41470_3772_1_962 → @Eq Real (ec41470_3772_1_1473 p) (ec41470_3772_1_1361 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1330 ec41470_3772_1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2024 p r (ec41470_3772_1_1361 p) (ec41470_3772_1_1473 p) ec41470_3772_1_1330 ec41470_3772_1_962 (ec41470_3772_1_2419 p r)

private theorem ec41470_3772_1_2454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_62 ec41470_3772_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_976 ec41470_3772_1_1183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2354 p r (ec41470_3772_1_1966 p r ec41470_3772_1_755 ec41470_3772_1_62 (ec41470_3772_1_1931 p r) (ec41470_3772_1_2118 p r))

private theorem ec41470_3772_1_2455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_976 ec41470_3772_1_1183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2454 p r ec41470_3772_1_218

private theorem ec41470_3772_1_2457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1076 p) (Nat.add ec41470_3772_1_407 ec41470_3772_1_490) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1076 p) ec41470_3772_1_220 (ec41470_3772_1_197 p) ec41470_3772_1_407 ec41470_3772_1_490 (ec41470_3772_1_1098 p ec41470_3772_1_128 ec41470_3772_1_311 (nat_lit 5865) (ec41470_3772_1_1079 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 270348)) (ec41470_3772_1_1790 p))) (ec41470_3772_1_1099 p (ec41470_3772_1_118 p) ec41470_3772_1_443 (nat_lit 256) (ec41470_3772_1_1088 p ec41470_3772_1_107 (ec41470_3772_1_118 p) (ec41470_3772_1_818 p) (ec41470_3772_1_1087 p))) (ec41470_3772_1_2440 p)

private theorem ec41470_3772_1_2458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1095 p) (Nat.add ec41470_3772_1_377 ec41470_3772_1_504) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1095 p) ec41470_3772_1_220 (ec41470_3772_1_197 p) ec41470_3772_1_377 ec41470_3772_1_504 (ec41470_3772_1_1100 p ec41470_3772_1_128 ec41470_3772_1_264 (nat_lit 5865) (ec41470_3772_1_1086 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824)) (ec41470_3772_1_1791 p))) (ec41470_3772_1_1097 p (ec41470_3772_1_118 p) ec41470_3772_1_461 (nat_lit 256) (ec41470_3772_1_1089 p ec41470_3772_1_112 (ec41470_3772_1_118 p) (ec41470_3772_1_821 p) (ec41470_3772_1_1080 p))) (ec41470_3772_1_2440 p)

private theorem ec41470_3772_1_2459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1302 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3772_1_903 p r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_858 ec41470_3772_1_940) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2265 p r (ec41470_3772_1_2017 p r ec41470_3772_1_574 (ec41470_3772_1_903 p r) (ec41470_3772_1_1926 p r) (ec41470_3772_1_2168 p r))

private theorem ec41470_3772_1_2460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_858 ec41470_3772_1_940) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2459 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec41470_3772_1_1010 p r))

private theorem ec41470_3772_1_2461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add (nat_lit 0) ec41470_3772_1_832) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1976 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1965 p r)) (ec41470_3772_1_2424 p r)

private theorem ec41470_3772_1_2462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add (nat_lit 0) ec41470_3772_1_832) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2461 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3772_1_2463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1076 p) (Nat.mul (Nat.succ (nat_lit 10)) ec41470_3772_1_678) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1096 p ec41470_3772_1_678 Bool.true (nat_lit 10) (ec41470_3772_1_2457 p)

private theorem ec41470_3772_1_2464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1095 p) (Nat.mul (Nat.succ (nat_lit 199)) ec41470_3772_1_675) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1102 p ec41470_3772_1_675 Bool.true (nat_lit 199) (ec41470_3772_1_2458 p)

private theorem ec41470_3772_1_2466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_606 ec41470_3772_1_928 → @LT.lt Real Real.instLT ec41470_3772_1_210 ec41470_3772_1_606 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_868 ec41470_3772_1_928) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1976 p r ec41470_3772_1_210 ec41470_3772_1_606 ec41470_3772_1_868 ec41470_3772_1_928 (ec41470_3772_1_2443 p r)

private theorem ec41470_3772_1_2467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1076 p) ec41470_3772_1_706 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1076 p) (Nat.add ec41470_3772_1_708 ec41470_3772_1_706) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1076 p) ec41470_3772_1_708 ec41470_3772_1_706 Bool.true Bool.false (ec41470_3772_1_2463 p)

private theorem ec41470_3772_1_2468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1095 p) ec41470_3772_1_711 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1095 p) (Nat.add ec41470_3772_1_714 ec41470_3772_1_711) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1095 p) ec41470_3772_1_714 ec41470_3772_1_711 Bool.true Bool.false (ec41470_3772_1_2464 p)

private theorem ec41470_3772_1_2474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_597 p) (ec41470_3772_1_598 p)) (Nat.add ec41470_3772_1_1083 ec41470_3772_1_1116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2234 p r (ec41470_3772_1_1966 p r ec41470_3772_1_607 (ec41470_3772_1_598 p) (ec41470_3772_1_1858 p r) (ec41470_3772_1_2180 p r))

private theorem ec41470_3772_1_2475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1200 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_799 ec41470_3772_1_1200) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_799 ec41470_3772_1_1200 Bool.true Bool.true (ec41470_3772_1_2449 p r)

private theorem ec41470_3772_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec41470_3772_1_135 ec41470_3772_1_62)) (Nat.add ec41470_3772_1_972 ec41470_3772_1_1193) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2377 p r (ec41470_3772_1_1963 p r ec41470_3772_1_755 ec41470_3772_1_62 (ec41470_3772_1_1931 p r) (ec41470_3772_1_2118 p r))

private theorem ec41470_3772_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_3772_1_1488) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1488 Bool.false (nat_lit 6399) (ec41470_3772_1_2455 p r)

private theorem ec41470_3772_1_2483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 131168)) ec41470_3772_1_870) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_870 Bool.true (nat_lit 131168) (ec41470_3772_1_2462 p r)

private theorem ec41470_3772_1_2484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1076 p) (Nat.add ec41470_3772_1_708 ec41470_3772_1_706) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2467 p (ec41470_3772_1_1096 p ec41470_3772_1_673 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1076 p) (ec41470_3772_1_163 p) (ec41470_3772_1_597 p) ec41470_3772_1_518 ec41470_3772_1_405 (ec41470_3772_1_1098 p (ec41470_3772_1_118 p) ec41470_3772_1_451 (nat_lit 11) (ec41470_3772_1_1079 p ec41470_3772_1_107 (ec41470_3772_1_118 p) (ec41470_3772_1_818 p) (ec41470_3772_1_1087 p))) (ec41470_3772_1_1088 p ec41470_3772_1_18 (ec41470_3772_1_597 p) ec41470_3772_1_335 (ec41470_3772_1_1623 p)) (ec41470_3772_1_488 p)))

private theorem ec41470_3772_1_2485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1095 p) (Nat.add ec41470_3772_1_714 ec41470_3772_1_711) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2468 p (ec41470_3772_1_1102 p ec41470_3772_1_669 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1095 p) (ec41470_3772_1_176 p) (ec41470_3772_1_598 p) ec41470_3772_1_505 ec41470_3772_1_391 (ec41470_3772_1_1100 p (ec41470_3772_1_118 p) ec41470_3772_1_456 (nat_lit 200) (ec41470_3772_1_1086 p ec41470_3772_1_112 (ec41470_3772_1_118 p) (ec41470_3772_1_821 p) (ec41470_3772_1_1080 p))) (ec41470_3772_1_1089 p ec41470_3772_1_17 (ec41470_3772_1_598 p) ec41470_3772_1_399 (ec41470_3772_1_1624 p)) (ec41470_3772_1_489 p)))

private theorem ec41470_3772_1_2486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1331) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1331 Bool.false (nat_lit 1023) (ec41470_3772_1_2460 p r)

private theorem ec41470_3772_1_2487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_630 p) (ec41470_3772_1_92 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1033 ec41470_3772_1_1135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2272 p r (ec41470_3772_1_1966 p r ec41470_3772_1_633 (ec41470_3772_1_92 p r) (ec41470_3772_1_1876 p r) (ec41470_3772_1_2176 p r))

private theorem ec41470_3772_1_2494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) ec41470_3772_1_71 ec41470_3772_1_1158 → @Eq Real ec41470_3772_1_71 ec41470_3772_1_390 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1480 ec41470_3772_1_1158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1973 p r ec41470_3772_1_390 ec41470_3772_1_71 ec41470_3772_1_1480 ec41470_3772_1_1158 (ec41470_3772_1_2480 p r)

private theorem ec41470_3772_1_2496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1413 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1492 ec41470_3772_1_1413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1492 ec41470_3772_1_1413 Bool.false Bool.false (ec41470_3772_1_2481 p r)

private theorem ec41470_3772_1_2500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_216 (ec41470_3772_1_631 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 270348) ec41470_3772_1_170 (ec41470_3772_1_974 p) (Nat.add ec41470_3772_1_708 ec41470_3772_1_706) ec41470_3772_1_216 (ec41470_3772_1_631 p) (Nat.mul (nat_lit 64515) ec41470_3772_1_263) (Nat.mul (nat_lit 256) ec41470_3772_1_388) (ec41470_3772_1_1099 p ec41470_3772_1_128 ec41470_3772_1_263 (nat_lit 64515) (ec41470_3772_1_1088 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 270348)) (ec41470_3772_1_1790 p))) (ec41470_3772_1_1098 p (ec41470_3772_1_597 p) ec41470_3772_1_388 (nat_lit 256) (ec41470_3772_1_1079 p ec41470_3772_1_18 (ec41470_3772_1_597 p) ec41470_3772_1_335 (ec41470_3772_1_1623 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_2484 p)

private theorem ec41470_3772_1_2501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_225 (ec41470_3772_1_627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 4897824) ec41470_3772_1_179 (ec41470_3772_1_973 p) (Nat.add ec41470_3772_1_714 ec41470_3772_1_711) ec41470_3772_1_225 (ec41470_3772_1_627 p) (Nat.mul (nat_lit 146625) ec41470_3772_1_278) (Nat.mul (nat_lit 32) ec41470_3772_1_394) (ec41470_3772_1_1097 p ec41470_3772_1_128 ec41470_3772_1_278 (nat_lit 146625) (ec41470_3772_1_1089 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4897824)) (ec41470_3772_1_1791 p))) (ec41470_3772_1_1100 p (ec41470_3772_1_598 p) ec41470_3772_1_394 (nat_lit 32) (ec41470_3772_1_1086 p ec41470_3772_1_17 (ec41470_3772_1_598 p) ec41470_3772_1_399 (ec41470_3772_1_1624 p))) (nat_lit 7) ((by decide +kernel)) (ec41470_3772_1_2485 p)

private theorem ec41470_3772_1_2507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_72 ec41470_3772_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_702 ec41470_3772_1_999) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2450 p r (ec41470_3772_1_2014 p r ec41470_3772_1_651 ec41470_3772_1_72 (ec41470_3772_1_2004 p r) (ec41470_3772_1_2016 p r))

private theorem ec41470_3772_1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_702 ec41470_3772_1_999) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2507 p r ec41470_3772_1_19

private theorem ec41470_3772_1_2509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1349 ec41470_3772_1_1625) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1349 ec41470_3772_1_1625 Bool.false Bool.false (ec41470_3772_1_2486 p r)

private theorem ec41470_3772_1_2521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1033 ec41470_3772_1_1135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2487 p r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3772_1_594 p) (ec41470_3772_1_47 p r) (ec41470_3772_1_70 p r) (ec41470_3772_1_2105 p))

private theorem ec41470_3772_1_2522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1282 Bool.false (nat_lit 1023) (ec41470_3772_1_2508 p r)

private theorem ec41470_3772_1_2523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_817 ec41470_3772_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1160 ec41470_3772_1_919) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1973 p r ec41470_3772_1_71 ec41470_3772_1_817 ec41470_3772_1_1160 ec41470_3772_1_919 (ec41470_3772_1_1963 p r ec41470_3772_1_695 ec41470_3772_1_71 (ec41470_3772_1_1920 p r) (ec41470_3772_1_2161 p r)) (ec41470_3772_1_2358 p r)

private theorem ec41470_3772_1_2524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1160 ec41470_3772_1_919) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2523 p r ec41470_3772_1_1181

private theorem ec41470_3772_1_2529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add ec41470_3772_1_500 ec41470_3772_1_560) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1561 p ec41470_3772_1_225 (ec41470_3772_1_627 p) ec41470_3772_1_500 ec41470_3772_1_560 (ec41470_3772_1_1633 p (nat_lit 146625) (ec41470_3772_1_2007 p)) (ec41470_3772_1_1556 p (ec41470_3772_1_598 p) ec41470_3772_1_544 (nat_lit 32) (ec41470_3772_1_1551 p ec41470_3772_1_199 (ec41470_3772_1_598 p) (ec41470_3772_1_1415 p) (ec41470_3772_1_1553 p))) (ec41470_3772_1_2501 p)

private theorem ec41470_3772_1_2531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1468 Bool.false (nat_lit 3199) (ec41470_3772_1_2521 p r)

private theorem ec41470_3772_1_2532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.mul (Nat.succ (nat_lit 255)) ec41470_3772_1_789) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1558 p ec41470_3772_1_789 Bool.true (nat_lit 255) (ec41470_3772_1_2529 p)

private theorem ec41470_3772_1_2533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add ec41470_3772_1_511 ec41470_3772_1_546) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1561 p ec41470_3772_1_216 (ec41470_3772_1_631 p) ec41470_3772_1_511 ec41470_3772_1_546 (ec41470_3772_1_1633 p (nat_lit 64515) (ec41470_3772_1_2007 p)) (ec41470_3772_1_1556 p (ec41470_3772_1_597 p) ec41470_3772_1_508 (nat_lit 256) (ec41470_3772_1_1551 p ec41470_3772_1_120 (ec41470_3772_1_597 p) (ec41470_3772_1_1255 p) (ec41470_3772_1_1878 p))) (ec41470_3772_1_2500 p)

private theorem ec41470_3772_1_2535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_2015 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1338 p r) ec41470_3772_1_73) (Nat.add ec41470_3772_1_840 ec41470_3772_1_896) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2283 p r (ec41470_3772_1_2212 p r)

private theorem ec41470_3772_1_2536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) ec41470_3772_1_952 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add ec41470_3772_1_822 ec41470_3772_1_952) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1559 p ec41470_3772_1_822 ec41470_3772_1_952 Bool.true Bool.false (ec41470_3772_1_2532 p)

private theorem ec41470_3772_1_2537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.mul (Nat.succ (nat_lit 31)) ec41470_3772_1_751) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1558 p ec41470_3772_1_751 Bool.true (nat_lit 31) (ec41470_3772_1_2533 p)

private theorem ec41470_3772_1_2538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_3772_1_1443) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1443 Bool.false (nat_lit 6399) (ec41470_3772_1_2524 p r)

private theorem ec41470_3772_1_2540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) ec41470_3772_1_1304 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add ec41470_3772_1_796 ec41470_3772_1_1304) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1559 p ec41470_3772_1_796 ec41470_3772_1_1304 Bool.true Bool.true (ec41470_3772_1_2537 p)

private theorem ec41470_3772_1_2551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1301 p) (ec41470_3772_1_1103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_931 ec41470_3772_1_813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2230 p r (ec41470_3772_1_2286 p r)

private theorem ec41470_3772_1_2552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_931 ec41470_3772_1_813) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2551 p r (ec41470_3772_1_1101 p)

private theorem ec41470_3772_1_2555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_630 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3772_1_180 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1073 ec41470_3772_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2269 p r (ec41470_3772_1_2262 p r)

private theorem ec41470_3772_1_2556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1073 ec41470_3772_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2555 p r (ec41470_3772_1_520 p).2.1

private theorem ec41470_3772_1_2557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1338 p r) (ec41470_3772_1_1302 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_837 ec41470_3772_1_878) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2290 p r (ec41470_3772_1_2248 p r)

private theorem ec41470_3772_1_2558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_837 ec41470_3772_1_878) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2557 p r (ec41470_3772_1_1315 p r).2

private theorem ec41470_3772_1_2570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1473 p) (ec41470_3772_1_1361 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1330 ec41470_3772_1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2452 p r (ec41470_3772_1_2014 p r ec41470_3772_1_589 (ec41470_3772_1_1473 p) (ec41470_3772_1_1936 p r) (ec41470_3772_1_2156 p r))

private theorem ec41470_3772_1_2571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 2047)) ec41470_3772_1_1280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1280 Bool.false (nat_lit 2047) (ec41470_3772_1_2552 p r)

private theorem ec41470_3772_1_2572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1456) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1456 Bool.false (nat_lit 3199) (ec41470_3772_1_2556 p r)

private theorem ec41470_3772_1_2573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1330 ec41470_3772_1_962) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2570 p r (ec41470_3772_1_1880 p)

private theorem ec41470_3772_1_2578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1276) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1276 Bool.false (nat_lit 1023) (ec41470_3772_1_2558 p r)

private theorem ec41470_3772_1_2587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1466 ec41470_3772_1_1355) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1466 ec41470_3772_1_1355 Bool.false Bool.false (ec41470_3772_1_2572 p r)

private theorem ec41470_3772_1_2589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_889 ec41470_3772_1_756) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2235 p r (ec41470_3772_1_2336 p r)

private theorem ec41470_3772_1_2590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_889 ec41470_3772_1_756) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2589 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3772_1_2591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1537) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1537 Bool.false (nat_lit 1023) (ec41470_3772_1_2573 p r)

private theorem ec41470_3772_1_2593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_71 ec41470_3772_1_390 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1480 ec41470_3772_1_1158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2494 p r (ec41470_3772_1_1966 p r ec41470_3772_1_695 ec41470_3772_1_71 (ec41470_3772_1_1920 p r) (ec41470_3772_1_2161 p r))

private theorem ec41470_3772_1_2594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1480 ec41470_3772_1_1158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2593 p r ec41470_3772_1_416

private theorem ec41470_3772_1_2595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1285 ec41470_3772_1_1297) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1285 ec41470_3772_1_1297 Bool.false Bool.false (ec41470_3772_1_2578 p r)

private theorem ec41470_3772_1_2601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1243) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1243 Bool.false (nat_lit 1023) (ec41470_3772_1_2590 p r)

private theorem ec41470_3772_1_2605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_3772_1_1694) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1694 Bool.false (nat_lit 6399) (ec41470_3772_1_2594 p r)

private theorem ec41470_3772_1_2607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1534 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1542 ec41470_3772_1_1534) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1542 ec41470_3772_1_1534 Bool.false Bool.false (ec41470_3772_1_2591 p r)

private theorem ec41470_3772_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3772_1_817 (ec41470_3772_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_923 ec41470_3772_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2379 p r (ec41470_3772_1_2238 p r)

private theorem ec41470_3772_1_2618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1530 ec41470_3772_1_1543) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2376 p r (ec41470_3772_1_2250 p r)

private theorem ec41470_3772_1_2620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1265 ec41470_3772_1_1299) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1265 ec41470_3772_1_1299 Bool.false Bool.false (ec41470_3772_1_2601 p r)

private theorem ec41470_3772_1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1760 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1700 ec41470_3772_1_1760) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1700 ec41470_3772_1_1760 Bool.false Bool.false (ec41470_3772_1_2605 p r)

private theorem ec41470_3772_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1460 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1338 p r) ec41470_3772_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_978 ec41470_3772_1_1277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2023 p r (ec41470_3772_1_1460 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1338 p r) ec41470_3772_1_73) ec41470_3772_1_978 ec41470_3772_1_1277 (ec41470_3772_1_2017 p r ec41470_3772_1_616 (ec41470_3772_1_1460 p r) (ec41470_3772_1_1978 p r) (ec41470_3772_1_2143 p r)) (ec41470_3772_1_2535 p r)

private theorem ec41470_3772_1_2633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1336 p) (ec41470_3772_1_1301 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_808 ec41470_3772_1_786) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2320 p r (ec41470_3772_1_2310 p r)

private theorem ec41470_3772_1_2635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_808 ec41470_3772_1_786) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2633 p r (ec41470_3772_1_1322 p)

private theorem ec41470_3772_1_2636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add ec41470_3772_1_822 ec41470_3772_1_952) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2536 p (ec41470_3772_1_1558 p ec41470_3772_1_933 Bool.false (nat_lit 8191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1555 p) (ec41470_3772_1_916 p) (ec41470_3772_1_1113 p) ec41470_3772_1_749 ec41470_3772_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec41470_3772_1_1555 p) (ec41470_3772_1_597 p) (ec41470_3772_1_598 p) ec41470_3772_1_517 ec41470_3772_1_540 (ec41470_3772_1_1554 p ec41470_3772_1_120 (ec41470_3772_1_597 p) (ec41470_3772_1_1255 p) (ec41470_3772_1_1878 p)) (ec41470_3772_1_1554 p ec41470_3772_1_199 (ec41470_3772_1_598 p) (ec41470_3772_1_1415 p) (ec41470_3772_1_1553 p))) (ec41470_3772_1_1551 p (nat_lit 1) (ec41470_3772_1_1113 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158500224)) (ec41470_3772_1_2008 p)) (ec41470_3772_1_2148 p)))

private theorem ec41470_3772_1_2638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_978 ec41470_3772_1_1277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2625 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3772_1_1449 p r) (ec41470_3772_1_1316 p r) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3772_1_563 (ec41470_3772_1_1316 p r) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))) ((by decide +kernel))).1 (ec41470_3772_1_1315 p r).1)

private theorem ec41470_3772_1_2640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_180 p) ec41470_3772_1_66) (Nat.add ec41470_3772_1_1049 ec41470_3772_1_874) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2257 p r (ec41470_3772_1_2396 p r)

private theorem ec41470_3772_1_2641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_923 ec41470_3772_1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2612 p r (ec41470_3772_1_2102 p)

private theorem ec41470_3772_1_2642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_934 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_92 p r) (ec41470_3772_1_794 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1503 ec41470_3772_1_1011) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2370 p r (ec41470_3772_1_2273 p r)

private theorem ec41470_3772_1_2649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1214 Bool.false (nat_lit 1023) (ec41470_3772_1_2635 p r)

private theorem ec41470_3772_1_2651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 6399)) ec41470_3772_1_1401) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1401 Bool.false (nat_lit 6399) (ec41470_3772_1_2641 p r)

private theorem ec41470_3772_1_2652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1526) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1526 Bool.false (nat_lit 1023) (ec41470_3772_1_2638 p r)

private theorem ec41470_3772_1_2655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1233 ec41470_3772_1_1642) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1233 ec41470_3772_1_1642 Bool.false Bool.false (ec41470_3772_1_2649 p r)

private theorem ec41470_3772_1_2660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_1319 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_743 ec41470_3772_1_808) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2425 p r (ec41470_3772_1_2284 p r)

private theorem ec41470_3772_1_2664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3772_1_1965 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1113 p) ec41470_3772_1_612) (Nat.add ec41470_3772_1_986 ec41470_3772_1_922) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2321 p r (ec41470_3772_1_2398 p r)

private theorem ec41470_3772_1_2665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_753 p) (ec41470_3772_1_203 p ec41470_3772_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1207 ec41470_3772_1_1386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1968 p r (ec41470_3772_1_753 p) (ec41470_3772_1_203 p ec41470_3772_1_66) ec41470_3772_1_1207 ec41470_3772_1_1386 (ec41470_3772_1_1963 p r ec41470_3772_1_781 (ec41470_3772_1_753 p) (ec41470_3772_1_1943 p r) (ec41470_3772_1_1964 p r)) (ec41470_3772_1_2640 p r)

private theorem ec41470_3772_1_2666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_73 ec41470_3772_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_882 ec41470_3772_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2401 p r (ec41470_3772_1_2332 p r)

private theorem ec41470_3772_1_2667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_882 ec41470_3772_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2666 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3772_1_2672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3772_1_615 ec41470_3772_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_927 ec41470_3772_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2434 p r (ec41470_3772_1_2330 p r)

private theorem ec41470_3772_1_2673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_927 ec41470_3772_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2672 p r ec41470_3772_1_421

private theorem ec41470_3772_1_2674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 44799)) ec41470_3772_1_1343) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1343 Bool.false (nat_lit 44799) (ec41470_3772_1_2667 p r)

private theorem ec41470_3772_1_2675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1207 ec41470_3772_1_1386) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2665 p r ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec41470_3772_1_722 p) (ec41470_3772_1_117 p) Bool.false (nat_lit 64) (nat_lit 1) (ec41470_3772_1_715 p) ((by decide +kernel))).1 (ec41470_3772_1_2103 p))

private theorem ec41470_3772_1_2676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1503 ec41470_3772_1_1011) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2642 p r ((ec41470_3772_1_828 p r).2.2.2.2.2.2.2.2.2.2.1 (ec41470_3772_1_2160 p r))

private theorem ec41470_3772_1_2678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3772_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec41470_3772_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_877 ec41470_3772_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2431 p r (ec41470_3772_1_2353 p r)

private theorem ec41470_3772_1_2679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_877 ec41470_3772_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2678 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) ((by decide +kernel)))

private theorem ec41470_3772_1_2680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 249)) ec41470_3772_1_1377) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1377 Bool.false (nat_lit 249) (ec41470_3772_1_2673 p r)

private theorem ec41470_3772_1_2683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3772_1_606 ec41470_3772_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_787 ec41470_3772_1_744) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2393 p r (ec41470_3772_1_2388 p r)

private theorem ec41470_3772_1_2684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_787 ec41470_3772_1_744) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2683 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_3772_1_2685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3772_1_1113 p) (ec41470_3772_1_916 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_977 ec41470_3772_1_1478) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2322 p r (ec41470_3772_1_2474 p r)

private theorem ec41470_3772_1_2686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1651) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1651 Bool.false (nat_lit 3199) (ec41470_3772_1_2675 p r)

private theorem ec41470_3772_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1681) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1681 Bool.false (nat_lit 3199) (ec41470_3772_1_2676 p r)

private theorem ec41470_3772_1_2698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1342) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1342 Bool.false (nat_lit 3199) (ec41470_3772_1_2679 p r)

private theorem ec41470_3772_1_2699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_911 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1390 ec41470_3772_1_911) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1390 ec41470_3772_1_911 Bool.false Bool.true (ec41470_3772_1_2680 p r)

private theorem ec41470_3772_1_2700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE ec41470_3772_1_126 ec41470_3772_1_604 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_735 ec41470_3772_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2451 p r (ec41470_3772_1_2368 p r)

private theorem ec41470_3772_1_2701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_735 ec41470_3772_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2700 p r ec41470_3772_1_423

private theorem ec41470_3772_1_2702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 38)) ec41470_3772_1_1173) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1173 Bool.true (nat_lit 38) (ec41470_3772_1_2684 p r)

private theorem ec41470_3772_1_2704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1657 ec41470_3772_1_1481) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1657 ec41470_3772_1_1481 Bool.false Bool.false (ec41470_3772_1_2686 p r)

private theorem ec41470_3772_1_2705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1588 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1688 ec41470_3772_1_1588) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1688 ec41470_3772_1_1588 Bool.false Bool.false (ec41470_3772_1_2687 p r)

private theorem ec41470_3772_1_2706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1354 ec41470_3772_1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1354 ec41470_3772_1_1459 Bool.false Bool.false (ec41470_3772_1_2698 p r)

private theorem ec41470_3772_1_2707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 3)) ec41470_3772_1_1159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1159 Bool.false (nat_lit 3) (ec41470_3772_1_2701 p r)

private theorem ec41470_3772_1_2716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3772_1_210 ec41470_3772_1_606 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_868 ec41470_3772_1_928) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2466 p r (ec41470_3772_1_2399 p r)

private theorem ec41470_3772_1_2717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_868 ec41470_3772_1_928) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2716 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec41470_3772_1_2719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1423 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1180 ec41470_3772_1_1423) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1180 ec41470_3772_1_1423 Bool.false Bool.true (ec41470_3772_1_2707 p r)

private theorem ec41470_3772_1_2720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_977 ec41470_3772_1_1478) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2685 p r (ec41470_3772_1_2148 p)

private theorem ec41470_3772_1_2722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 1900)) ec41470_3772_1_1310) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1310 Bool.true (nat_lit 1900) (ec41470_3772_1_2717 p r)

private theorem ec41470_3772_1_2732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.mul (Nat.succ (nat_lit 3199)) ec41470_3772_1_1648) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1970 p r ec41470_3772_1_1648 Bool.false (nat_lit 3199) (ec41470_3772_1_2720 p r)

private theorem ec41470_3772_1_2733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1506 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1337 ec41470_3772_1_1506) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1337 ec41470_3772_1_1506 Bool.true Bool.false (ec41470_3772_1_2722 p r)

private theorem ec41470_3772_1_2737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1658 ec41470_3772_1_1840) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1658 ec41470_3772_1_1840 Bool.false Bool.false (ec41470_3772_1_2732 p r)

private theorem ec41470_3772_1_2795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3772_1_934 p r) (ec41470_3772_1_1293 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1001 ec41470_3772_1_1372) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2295 p r (ec41470_3772_1_2664 p r)

private theorem ec41470_3772_1_2799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1525 ec41470_3772_1_1809) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2411 p r (ec41470_3772_1_2618 p r)

private theorem ec41470_3772_1_2837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1265 ec41470_3772_1_1299) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2620 p r (ec41470_3772_1_2522 p r)

private theorem ec41470_3772_1_2839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1492 ec41470_3772_1_1413) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2496 p r (ec41470_3772_1_2651 p r)

private theorem ec41470_3772_1_2849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1285 ec41470_3772_1_1297) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2595 p r (ec41470_3772_1_2571 p r)

private theorem ec41470_3772_1_2854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1555 p) (Nat.add ec41470_3772_1_796 ec41470_3772_1_1304) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2540 p (ec41470_3772_1_2636 p)

private theorem ec41470_3772_1_2875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_227 (ec41470_3772_1_1131 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 158500224) ec41470_3772_1_298 (ec41470_3772_1_1532 p) (Nat.add ec41470_3772_1_796 ec41470_3772_1_1304) ec41470_3772_1_227 (ec41470_3772_1_1131 p) (Nat.mul (nat_lit 1237515) ec41470_3772_1_478) (Nat.mul (nat_lit 256) ec41470_3772_1_351) (ec41470_3772_1_1556 p ec41470_3772_1_128 ec41470_3772_1_478 (nat_lit 1237515) (ec41470_3772_1_1551 p ec41470_3772_1_39 ec41470_3772_1_128 (ec41470_3772_1_1154 p) (ec41470_3772_1_1953 p))) (ec41470_3772_1_1557 p (ec41470_3772_1_1113 p) ec41470_3772_1_351 (nat_lit 256) (ec41470_3772_1_1554 p (nat_lit 1) (ec41470_3772_1_1113 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158500224)) (ec41470_3772_1_2008 p))) (nat_lit 31) ((by decide +kernel)) (ec41470_3772_1_2854 p)

private theorem ec41470_3772_1_2876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_799 ec41470_3772_1_1200) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2475 p r (ec41470_3772_1_2702 p r)

private theorem ec41470_3772_1_2880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1390 ec41470_3772_1_911) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2699 p r (ec41470_3772_1_2483 p r)

private theorem ec41470_3772_1_2889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1337 ec41470_3772_1_1506) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2733 p r (ec41470_3772_1_2382 p r)

private theorem ec41470_3772_1_2894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1749 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1547 ec41470_3772_1_1749) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1547 ec41470_3772_1_1749 Bool.true Bool.true (ec41470_3772_1_2880 p r)

private theorem ec41470_3772_1_2898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) (Nat.add ec41470_3772_1_330 ec41470_3772_1_477) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1582 p ec41470_3772_1_227 (ec41470_3772_1_1131 p) ec41470_3772_1_330 ec41470_3772_1_477 (ec41470_3772_1_1585 p ec41470_3772_1_128 ec41470_3772_1_290 (nat_lit 1237515) (ec41470_3772_1_1573 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 324474242048)) (ec41470_3772_1_1948 p))) (ec41470_3772_1_1579 p (ec41470_3772_1_1113 p) ec41470_3772_1_379 (nat_lit 256) (ec41470_3772_1_1578 p ec41470_3772_1_43 (ec41470_3772_1_1113 p) ec41470_3772_1_380 (ec41470_3772_1_1895 p))) (ec41470_3772_1_2875 p)

private theorem ec41470_3772_1_2899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec41470_3772_1_634) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1584 p ec41470_3772_1_634 Bool.true (nat_lit 65535) (ec41470_3772_1_2898 p)

private theorem ec41470_3772_1_2900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1679 p) (Nat.add ec41470_3772_1_359 ec41470_3772_1_480) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1679 p) ec41470_3772_1_227 (ec41470_3772_1_1131 p) ec41470_3772_1_359 ec41470_3772_1_480 (ec41470_3772_1_1682 p ec41470_3772_1_128 ec41470_3772_1_273 (nat_lit 1237515) (ec41470_3772_1_1678 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4952108)) (ec41470_3772_1_1984 p))) (ec41470_3772_1_1680 p (ec41470_3772_1_1113 p) ec41470_3772_1_408 (nat_lit 256) (ec41470_3772_1_1674 p ec41470_3772_1_40 (ec41470_3772_1_1113 p) ec41470_3772_1_409 (ec41470_3772_1_1921 p))) (ec41470_3772_1_2875 p)

private theorem ec41470_3772_1_2901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) ec41470_3772_1_881 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) (Nat.add ec41470_3772_1_680 ec41470_3772_1_881) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1574 p) ec41470_3772_1_680 ec41470_3772_1_881 Bool.true Bool.true (ec41470_3772_1_2899 p)

private theorem ec41470_3772_1_2902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1679 p) ec41470_3772_1_686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1679 p) (Nat.add ec41470_3772_1_632 ec41470_3772_1_686) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1679 p) ec41470_3772_1_632 ec41470_3772_1_686 Bool.true Bool.false (ec41470_3772_1_2900 p)

private theorem ec41470_3772_1_2903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1542 ec41470_3772_1_1534) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2607 p r (ec41470_3772_1_2652 p r)

private theorem ec41470_3772_1_2911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1657 ec41470_3772_1_1481) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2704 p r (ec41470_3772_1_2531 p r)

private theorem ec41470_3772_1_2915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1668 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1810 ec41470_3772_1_1668) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1810 ec41470_3772_1_1668 Bool.false Bool.true (ec41470_3772_1_2903 p r)

private theorem ec41470_3772_1_2919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1354 ec41470_3772_1_1459) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2706 p r (ec41470_3772_1_2538 p r)

private theorem ec41470_3772_1_2921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1679 p) (Nat.add ec41470_3772_1_632 ec41470_3772_1_686) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2902 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1679 p) ec41470_3772_1_635 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3772_1_1679 p) (ec41470_3772_1_1113 p) (ec41470_3772_1_1332 p) ec41470_3772_1_329 ec41470_3772_1_440 (ec41470_3772_1_1678 p ec41470_3772_1_40 (ec41470_3772_1_1113 p) ec41470_3772_1_409 (ec41470_3772_1_1921 p)) (ec41470_3772_1_1674 p ec41470_3772_1_97 (ec41470_3772_1_1332 p) (ec41470_3772_1_1238 p) (ec41470_3772_1_1675 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg_q842 Bool.false (ec41470_3772_1_1092 p))))

private theorem ec41470_3772_1_2923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1466 ec41470_3772_1_1355) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2587 p r (ec41470_3772_1_2674 p r)

private theorem ec41470_3772_1_2924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1917 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1811 ec41470_3772_1_1917) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1811 ec41470_3772_1_1917 Bool.false Bool.false (ec41470_3772_1_2911 p r)

private theorem ec41470_3772_1_2926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1731 ec41470_3772_1_1875) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1731 ec41470_3772_1_1875 Bool.false Bool.false (ec41470_3772_1_2919 p r)

private theorem ec41470_3772_1_2929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1870 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1737 ec41470_3772_1_1870) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1737 ec41470_3772_1_1870 Bool.false Bool.false (ec41470_3772_1_2923 p r)

private theorem ec41470_3772_1_2935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_227 (ec41470_3772_1_1344 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 4952108) ec41470_3772_1_188 (ec41470_3772_1_1650 p) (Nat.add ec41470_3772_1_632 ec41470_3772_1_686) ec41470_3772_1_227 (ec41470_3772_1_1344 p) (Nat.mul (nat_lit 1237515) ec41470_3772_1_246) (Nat.mul (nat_lit 256) ec41470_3772_1_448) (ec41470_3772_1_1680 p ec41470_3772_1_128 ec41470_3772_1_246 (nat_lit 1237515) (ec41470_3772_1_1674 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4952108)) (ec41470_3772_1_1984 p))) (ec41470_3772_1_1682 p (ec41470_3772_1_1332 p) ec41470_3772_1_448 (nat_lit 256) (ec41470_3772_1_1678 p ec41470_3772_1_97 (ec41470_3772_1_1332 p) (ec41470_3772_1_1238 p) (ec41470_3772_1_1675 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_2921 p)

private theorem ec41470_3772_1_2941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1574 p) (Nat.add ec41470_3772_1_680 ec41470_3772_1_881) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2901 p (ec41470_3772_1_1584 p ec41470_3772_1_829 Bool.true (nat_lit 255) (ec41470_3772_1_1582 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec41470_3772_1_1113 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec41470_3772_1_1092 p) ec41470_3772_1_233) ec41470_3772_1_462 ec41470_3772_1_638 (ec41470_3772_1_1585 p (ec41470_3772_1_1113 p) ec41470_3772_1_368 (nat_lit 65536) (ec41470_3772_1_1573 p ec41470_3772_1_43 (ec41470_3772_1_1113 p) ec41470_3772_1_380 (ec41470_3772_1_1895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_1574 p) (ec41470_3772_1_1092 p) ec41470_3772_1_233 ec41470_3772_1_427 ec41470_3772_1_372 (ec41470_3772_1_1578 p ec41470_3772_1_91 (ec41470_3772_1_1092 p) (ec41470_3772_1_1239 p) (ec41470_3772_1_1576 p)) (ec41470_3772_1_1631 p (nat_lit 1048576) (ec41470_3772_1_1993 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec41470_3772_1_1092 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1092 p) (ec41470_3772_1_2147 p)))))

private theorem ec41470_3772_1_2942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.add ec41470_3772_1_463 ec41470_3772_1_551) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1618 p ec41470_3772_1_227 (ec41470_3772_1_1344 p) ec41470_3772_1_463 ec41470_3772_1_551 (ec41470_3772_1_1613 p ec41470_3772_1_128 ec41470_3772_1_369 (nat_lit 1237515) (ec41470_3772_1_1608 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50176440)) (ec41470_3772_1_1998 p))) (ec41470_3772_1_1615 p (ec41470_3772_1_1332 p) ec41470_3772_1_543 (nat_lit 256) (ec41470_3772_1_1605 p ec41470_3772_1_168 (ec41470_3772_1_1332 p) ec41470_3772_1_991 (ec41470_3772_1_1607 p))) (ec41470_3772_1_2935 p)

private theorem ec41470_3772_1_2944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.mul (Nat.succ (nat_lit 9)) ec41470_3772_1_752) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1616 p ec41470_3772_1_752 Bool.true (nat_lit 9) (ec41470_3772_1_2942 p)

private theorem ec41470_3772_1_2945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) ec41470_3772_1_523 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.add ec41470_3772_1_801 ec41470_3772_1_523) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1612 p ec41470_3772_1_801 ec41470_3772_1_523 Bool.true Bool.true (ec41470_3772_1_2944 p)

private theorem ec41470_3772_1_2951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_205 (ec41470_3772_1_1092 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 324474242048) ec41470_3772_1_177 (ec41470_3772_1_1545 p) (Nat.add ec41470_3772_1_680 ec41470_3772_1_881) ec41470_3772_1_205 (ec41470_3772_1_1092 p) (Nat.mul (nat_lit 315755264) ec41470_3772_1_296) (ec41470_3772_1_234 ec41470_3772_1_91) (ec41470_3772_1_1631 p (nat_lit 315755264) (ec41470_3772_1_1993 p)) (ec41470_3772_1_1573 p ec41470_3772_1_91 (ec41470_3772_1_1092 p) (ec41470_3772_1_1239 p) (ec41470_3772_1_1576 p)) (nat_lit 255) ((by decide +kernel)) (ec41470_3772_1_2941 p)

private theorem ec41470_3772_1_2952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.add ec41470_3772_1_801 ec41470_3772_1_523) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2945 p (ec41470_3772_1_1616 p ec41470_3772_1_446 Bool.true (nat_lit 12260461) (ec41470_3772_1_1618 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1609 p)) (ec41470_3772_1_2035 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec41470_3772_1_2958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1663 p) (Nat.add ec41470_3772_1_339 ec41470_3772_1_470) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3772_1_1663 p) ec41470_3772_1_205 (ec41470_3772_1_1092 p) ec41470_3772_1_339 ec41470_3772_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1663 p) ec41470_3772_1_128 ec41470_3772_1_266 (nat_lit 315755264) (ec41470_3772_1_1665 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1263021064)) (ec41470_3772_1_1985 p))) (ec41470_3772_1_1661 p ec41470_3772_1_115 (ec41470_3772_1_1092 p) (ec41470_3772_1_1402 p) (ec41470_3772_1_1662 p)) (ec41470_3772_1_2951 p)

private theorem ec41470_3772_1_2959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1663 p) ec41470_3772_1_643 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1663 p) (Nat.add ec41470_3772_1_641 ec41470_3772_1_643) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1663 p) ec41470_3772_1_641 ec41470_3772_1_643 Bool.true Bool.false (ec41470_3772_1_2958 p)

private theorem ec41470_3772_1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1663 p) (Nat.add ec41470_3772_1_641 ec41470_3772_1_643) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2959 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3772_1_1663 p) (ec41470_3772_1_1301 p) (ec41470_3772_1_1103 p) ec41470_3772_1_367 ec41470_3772_1_447 (ec41470_3772_1_1665 p ec41470_3772_1_35 (ec41470_3772_1_1301 p) ec41470_3772_1_366 (ec41470_3772_1_1918 p)) (ec41470_3772_1_1665 p ec41470_3772_1_115 (ec41470_3772_1_1092 p) (ec41470_3772_1_1402 p) (ec41470_3772_1_1662 p)) (ec41470_3772_1_1101 p))

private theorem ec41470_3772_1_2968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1609 p) (Nat.add ec41470_3772_1_1003 ec41470_3772_1_997) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1612 p ec41470_3772_1_1003 ec41470_3772_1_997 Bool.true Bool.true (ec41470_3772_1_1612 p ec41470_3772_1_549 ec41470_3772_1_774 Bool.false Bool.true (ec41470_3772_1_1616 p ec41470_3772_1_501 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3772_1_1609 p) ec41470_3772_1_228 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_450 (nat_lit 0) (ec41470_3772_1_1608 p ec41470_3772_1_56 ec41470_3772_1_228 ec41470_3772_1_355 (ec41470_3772_1_1952 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_1609 p)) ec41470_3772_1_420)) (ec41470_3772_1_1616 p ec41470_3772_1_737 Bool.true (nat_lit 16383) (ec41470_3772_1_1618 p ec41470_3772_1_614 ec41470_3772_1_223 ec41470_3772_1_542 ec41470_3772_1_469 (ec41470_3772_1_1613 p ec41470_3772_1_587 ec41470_3772_1_516 (nat_lit 10) (ec41470_3772_1_1608 p ec41470_3772_1_103 ec41470_3772_1_587 ec41470_3772_1_629 (ec41470_3772_1_1906 p))) (ec41470_3772_1_1615 p ec41470_3772_1_128 ec41470_3772_1_393 (nat_lit 7) (ec41470_3772_1_2035 p)) ec41470_3772_1_2052))) (ec41470_3772_1_2952 p)

private theorem ec41470_3772_1_2969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec41470_3772_1_1301 p) ec41470_3772_1_284 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1263021064) ec41470_3772_1_183 (ec41470_3772_1_1637 p) (Nat.add ec41470_3772_1_641 ec41470_3772_1_643) (ec41470_3772_1_1301 p) ec41470_3772_1_284 (ec41470_3772_1_221 ec41470_3772_1_35) ec41470_3772_1_344 (ec41470_3772_1_1661 p ec41470_3772_1_35 (ec41470_3772_1_1301 p) ec41470_3772_1_366 (ec41470_3772_1_1918 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3772_1_1663 p) ec41470_3772_1_205 ec41470_3772_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3772_1_1663 p) ec41470_3772_1_128 ec41470_3772_1_262 (nat_lit 315755264) (ec41470_3772_1_1661 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1263021064)) (ec41470_3772_1_1985 p)))) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_2961 p)

private theorem ec41470_3772_1_2975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1432 p) (Nat.add ec41470_3772_1_288 ec41470_3772_1_269) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_1437 p (ec41470_3772_1_1301 p) ec41470_3772_1_284 ec41470_3772_1_288 ec41470_3772_1_269 (ec41470_3772_1_1434 p ec41470_3772_1_57 (ec41470_3772_1_1301 p) ec41470_3772_1_385 (ec41470_3772_1_1431 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3772_1_1432 p) ec41470_3772_1_128 ec41470_3772_1_157 (nat_lit 315755264) (ec41470_3772_1_1434 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1263021060)) (ec41470_3772_1_1829 p))) (ec41470_3772_1_2969 p)

private theorem ec41470_3772_1_2976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1432 p) ec41470_3772_1_412 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1432 p) (Nat.add ec41470_3772_1_568 ec41470_3772_1_412) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3772_1_1432 p) ec41470_3772_1_568 ec41470_3772_1_412 Bool.true Bool.true (ec41470_3772_1_2975 p)

private theorem ec41470_3772_1_2977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1349 ec41470_3772_1_1625) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2509 p r (ec41470_3772_1_2837 p r)

private theorem ec41470_3772_1_2978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1432 p) (Nat.add ec41470_3772_1_568 ec41470_3772_1_412) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2976 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3772_1_1432 p) ec41470_3772_1_249 Bool.true (nat_lit 315755263) (ec41470_3772_1_1437 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3772_1_128 (nat_lit 0) ec41470_3772_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3772_1_1432 p)) (ec41470_3772_1_1433 p (nat_lit 1) ec41470_3772_1_128 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1263021060)) (ec41470_3772_1_1829 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec41470_3772_1_2981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_742 (ec41470_3772_1_1332 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 50176440) ec41470_3772_1_301 (ec41470_3772_1_1567 p) (Nat.add ec41470_3772_1_1003 ec41470_3772_1_997) ec41470_3772_1_742 (ec41470_3772_1_1332 p) (Nat.add ec41470_3772_1_457 ec41470_3772_1_531) (ec41470_3772_1_317 ec41470_3772_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec41470_3772_1_1609 p) ec41470_3772_1_228 ec41470_3772_1_613 ec41470_3772_1_457 ec41470_3772_1_531 (ec41470_3772_1_1605 p ec41470_3772_1_56 ec41470_3772_1_228 ec41470_3772_1_355 (ec41470_3772_1_1952 p)) (ec41470_3772_1_1615 p ec41470_3772_1_587 ec41470_3772_1_507 (nat_lit 64) (ec41470_3772_1_1605 p ec41470_3772_1_103 ec41470_3772_1_587 ec41470_3772_1_629 (ec41470_3772_1_1906 p)))) (ec41470_3772_1_1608 p ec41470_3772_1_168 (ec41470_3772_1_1332 p) ec41470_3772_1_991 (ec41470_3772_1_1607 p)) (nat_lit 2559) ((by decide +kernel)) (ec41470_3772_1_2968 p)

private theorem ec41470_3772_1_2982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1319 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1263021060) ec41470_3772_1_119 (ec41470_3772_1_1399 p) (Nat.add ec41470_3772_1_568 ec41470_3772_1_412) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3772_1_1319 p) (nat_lit 0) ec41470_3772_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec41470_3772_1_1432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3772_1_1432 p) (ec41470_3772_1_1301 p) ec41470_3772_1_270 (ec41470_3772_1_1433 p ec41470_3772_1_57 (ec41470_3772_1_1301 p) ec41470_3772_1_385 (ec41470_3772_1_1431 p))) (nat_lit 0) ((by decide +kernel)) (ec41470_3772_1_2978 p)

private theorem ec41470_3772_1_2983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec41470_3772_1_1301 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec41470_3772_1_128)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec41470_3772_1_1301 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec41470_3772_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64) (ec41470_3772_1_1301 p) ec41470_3772_1_128 (ec41470_3772_1_2982 p)

private theorem ec41470_3772_1_2984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1899 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1789 ec41470_3772_1_1899) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1789 ec41470_3772_1_1899 Bool.false Bool.true (ec41470_3772_1_2977 p r)

private theorem ec41470_3772_1_2985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_742 (ec41470_3772_1_1332 p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3772_1_1319 p) ec41470_3772_1_214 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3772_1_1319 p) ec41470_3772_1_214) (ec41470_3772_1_1332 p) ec41470_3772_1_742 (ec41470_3772_1_2983 p)

private theorem ec41470_3772_1_3011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1700 ec41470_3772_1_1760) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2624 p r (ec41470_3772_1_2839 p r)

private theorem ec41470_3772_1_3030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1233 ec41470_3772_1_1642) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2655 p r (ec41470_3772_1_2849 p r)

private theorem ec41470_3772_1_3066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1180 ec41470_3772_1_1423) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2719 p r (ec41470_3772_1_2876 p r)

private theorem ec41470_3772_1_3074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1774 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1669 ec41470_3772_1_1774) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1669 ec41470_3772_1_1774 Bool.true Bool.false (ec41470_3772_1_3066 p r)

private theorem ec41470_3772_1_3133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1737 ec41470_3772_1_1870) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2929 p r (ec41470_3772_1_2799 p r)

private theorem ec41470_3772_1_3144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1547 ec41470_3772_1_1749) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2894 p r (ec41470_3772_1_2889 p r)

private theorem ec41470_3772_1_3150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1849 ec41470_3772_1_1940) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1849 ec41470_3772_1_1940 Bool.true Bool.false (ec41470_3772_1_3144 p r)

private theorem ec41470_3772_1_3181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1731 ec41470_3772_1_1875) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2926 p r (ec41470_3772_1_3011 p r)

private theorem ec41470_3772_1_3184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_1988 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1942 ec41470_3772_1_1988) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_1942 ec41470_3772_1_1988 Bool.false Bool.false (ec41470_3772_1_3181 p r)

private theorem ec41470_3772_1_3193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec41470_3772_1_1319 p) ec41470_3772_1_214 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3772_1_2985 p (ec41470_3772_1_2981 p)

private theorem ec41470_3772_1_3194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec41470_3772_1_214 (ec41470_3772_1_1319 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec41470_3772_1_1319 p) ec41470_3772_1_214 (ec41470_3772_1_3193 p)

private theorem ec41470_3772_1_3240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1669 ec41470_3772_1_1774) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3074 p r (ec41470_3772_1_3030 p r)

private theorem ec41470_3772_1_3247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) ec41470_3772_1_1959 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_1877 ec41470_3772_1_1959) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2019 p r ec41470_3772_1_1877 ec41470_3772_1_1959 Bool.true Bool.true (ec41470_3772_1_3240 p r)

private theorem ec41470_3772_1_3248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.add ec41470_3772_1_743 ec41470_3772_1_808) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2660 p r (ec41470_3772_1_3194 p)

private theorem ec41470_3772_1_3251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_2015 p r) (Nat.mul (Nat.succ (nat_lit 1023)) ec41470_3772_1_1188) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_2022 p r ec41470_3772_1_1188 Bool.true (nat_lit 1023) (ec41470_3772_1_3248 p r)

private theorem ec41470_3772_1_3272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_1849 ec41470_3772_1_1940) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_3150 p r (ec41470_3772_1_3133 p r)

private theorem ec41470_3772_1_3273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) ec41470_3772_1_2090 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3772_1_1965 p r) (Nat.add ec41470_3772_1_2030 ec41470_3772_1_2090) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3772_1_1972 p r ec41470_3772_1_2030 ec41470_3772_1_2090 Bool.true Bool.false (ec41470_3772_1_3272 p r)

private theorem ec41470_3772_1_3337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), Not (ec41470_3772_1_25 (ec41470_3772_1_1449 p r) (ec41470_3772_1_1457 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (h : Not (ec41470_3772_1_25 (ec41470_3772_1_1449 p r) (ec41470_3772_1_1457 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 7441876) ec41470_3772_1_811 (ec41470_3772_1_1957 p r) (Nat.add ec41470_3772_1_2030 ec41470_3772_1_2090) (ec41470_3772_1_3273 p r (ec41470_3772_1_3184 p r (ec41470_3772_1_2924 p r (ec41470_3772_1_2737 p r (ec41470_3772_1_2705 p r (ec41470_3772_1_1970 p r ec41470_3772_1_1568 Bool.false (nat_lit 3199) (ec41470_3772_1_2795 p r (ec41470_3772_1_145 (ec41470_3772_1_903 p r) (ec41470_3772_1_1092 p) (ec41470_3772_1_2160 p r) (ec41470_3772_1_2447 p r (ec41470_3772_1_3247 p r (ec41470_3772_1_2984 p r (ec41470_3772_1_2915 p r (ec41470_3772_1_2019 p r ec41470_3772_1_1405 ec41470_3772_1_1221 Bool.true Bool.true (ec41470_3772_1_2022 p r ec41470_3772_1_1394 Bool.true (nat_lit 1023) (ec41470_3772_1_2249 p r (ec41470_3772_1_1472 p (ec41470_3772_1_3336 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec41470_3772_1_3336 p r) (ec41470_3772_1_1457 p) h) (ec41470_3772_1_2166 p)))) (ec41470_3772_1_3251 p r)))))))))))))) ((by decide +kernel))

private theorem ec41470_3772_1_3338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), ec41470_3772_1_25 (ec41470_3772_1_1449 p r) (ec41470_3772_1_1457 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @Classical.byContradiction (ec41470_3772_1_25 (ec41470_3772_1_1449 p r) (ec41470_3772_1_1457 p)) (ec41470_3772_1_3337 p r)

private theorem ec41470_3772_1_3339_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p)) (ec41470_3772_1_25 (ec41470_3772_1_1228 p) (ec41470_3772_1_1457 p)) → And (ec41470_3772_1_25 (ec41470_3772_1_1449 p r) (ec41470_3772_1_1457 p)) (And (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p)) (ec41470_3772_1_25 (ec41470_3772_1_1228 p) (ec41470_3772_1_1457 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ @And.intro (ec41470_3772_1_25 (ec41470_3772_1_1449 p r) (ec41470_3772_1_1457 p)) (And (ec41470_3772_1_25 (ec41470_3772_1_1321 p r) (ec41470_3772_1_1457 p)) (ec41470_3772_1_25 (ec41470_3772_1_1228 p) (ec41470_3772_1_1457 p))) (ec41470_3772_1_3338 p r)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3339_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3772_1_3339_q842_oai
