-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_6711_1g1_1451_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:54.868285+00:00
-- url     : https://prove2.me/submissions/06cbba94-b7f0-42e6-9888-676c7c3804d1

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_4a.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_chargeInv_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_05.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_ratioLe_q842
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
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

private theorem ec83087_3436_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_80 (ec83087_3436_1_215 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_78 (ec83087_3436_1_213 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L) (ec83087_3436_1_220 p L)

private theorem ec83087_3436_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_76 (ec83087_3436_1_211 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L) (ec83087_3436_1_232 p L)

private theorem ec83087_3436_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_75 (ec83087_3436_1_209 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L) (ec83087_3436_1_233 p L)

private theorem ec83087_3436_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_74 (ec83087_3436_1_207 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L) (ec83087_3436_1_234 p L)

private theorem ec83087_3436_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_72 (ec83087_3436_1_206 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L) (ec83087_3436_1_235 p L)

private theorem ec83087_3436_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_71 (ec83087_3436_1_202 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L) (ec83087_3436_1_236 p L)

private theorem ec83087_3436_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_68 (ec83087_3436_1_201 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L) (ec83087_3436_1_237 p L)

private theorem ec83087_3436_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_63 (ec83087_3436_1_197 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_55 (ec83087_3436_1_192 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_51 (ec83087_3436_1_191 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_46 (ec83087_3436_1_180 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_45 (ec83087_3436_1_159 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_44 (ec83087_3436_1_146 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) (Nat.mul (nat_lit 256) ec83087_3436_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L ec83087_3436_1_10 ec83087_3436_1_105 (nat_lit 256) (ec83087_3436_1_270 p L)

private theorem ec83087_3436_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10)) (Nat.mul (nat_lit 10) ec83087_3436_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_10 ec83087_3436_1_104 (nat_lit 10) (ec83087_3436_1_268 p L)

private theorem ec83087_3436_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_38 (ec83087_3436_1_141 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_36 (ec83087_3436_1_118 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_9 ec83087_3436_1_102 → @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) ec83087_3436_1_9 ec83087_3436_1_108 ec83087_3436_1_102 (ec83087_3436_1_273 p L)

private theorem ec83087_3436_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_13)) (Nat.mul (nat_lit 10) ec83087_3436_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_13 ec83087_3436_1_98 (nat_lit 10) (ec83087_3436_1_281 p L)

private theorem ec83087_3436_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_29 (ec83087_3436_1_96 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) ec83087_3436_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3436_1_216 p L) ec83087_3436_1_25 ec83087_3436_1_9 ec83087_3436_1_100 ec83087_3436_1_101 (ec83087_3436_1_284 p L)

private theorem ec83087_3436_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53)) (Nat.mul (nat_lit 594) ec83087_3436_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_53 ec83087_3436_1_91 (nat_lit 594) (ec83087_3436_1_293 p L)

private theorem ec83087_3436_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_97 ec83087_3436_1_107 (ec83087_3436_1_304 p L)

private theorem ec83087_3436_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_282 p L (ec83087_3436_1_276 p L)

private theorem ec83087_3436_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_340 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_3436_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_294 p L (ec83087_3436_1_275 p L)

private theorem ec83087_3436_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_12 ec83087_3436_1_93 → @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) ec83087_3436_1_12 ec83087_3436_1_153 ec83087_3436_1_93 (ec83087_3436_1_346 p L)

private theorem ec83087_3436_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_311 p L (ec83087_3436_1_272 p L)

private theorem ec83087_3436_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_350 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3436_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_349 p L (ec83087_3436_1_286 p L)

private theorem ec83087_3436_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_372 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_6711_1g1_3 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (@LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_35 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_39 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

omit fit hP hm hL in
private theorem ec83087_6711_1g1_41 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_52 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec83087_6711_1g1_39 (nat_lit 0)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) n)) (@LT.lt Real Real.instLT (ec83087_6711_1g1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_6711_1g1_64 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_64 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_64 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_64 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_64 p) → @LE.le Real Real.instLE (ec83087_6711_1g1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_6711_1g1_64 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_92 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec83087_6711_1g1_76 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_6711_1g1_76 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_6711_1g1_76

omit fit hP hm hL in
private theorem ec83087_6711_1g1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_6711_1g1_110) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_6711_1g1_110

omit fit hP hm hL in
private theorem ec83087_6711_1g1_143 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6711_1g1_97), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 s ec83087_6711_1g1_97 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_6711_1g1_97

omit fit hP hm hL in
private theorem ec83087_6711_1g1_147 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_6711_1g1_110) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_6711_1g1_110

omit fit hP hm hL in
private theorem ec83087_6711_1g1_149 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6711_1g1_97) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_6711_1g1_97

omit fit hP hm hL in
private theorem ec83087_6711_1g1_156 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6711_1g1_97) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_6711_1g1_97

omit fit hP hm hL in
private theorem ec83087_6711_1g1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_6711_1g1_110) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_6711_1g1_110

omit fit hP hm hL in
private theorem ec83087_6711_1g1_170 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_6711_1g1_110) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec83087_6711_1g1_110 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_6711_1g1_110

omit fit hP hm hL in
private theorem ec83087_6711_1g1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6711_1g1_97) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_97 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_6711_1g1_97

omit fit hP hm hL in
private theorem ec83087_6711_1g1_178 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6711_1g1_97) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_6711_1g1_97 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_6711_1g1_97

omit fit hP hm hL in
private theorem ec83087_6711_1g1_179 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_6711_1g1_110), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 s ec83087_6711_1g1_110 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_6711_1g1_110

omit fit hP hm hL in
private theorem ec83087_6711_1g1_231 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_68)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_68) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_41 p ec83087_6711_1g1_68 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_65)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_65)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_65) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_41 p ec83087_6711_1g1_65 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_65)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_234 p).2.1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6711_1g1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_233 p).2.1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_64 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) ec83087_6711_1g1_61)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) ec83087_6711_1g1_61)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_64 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_64 p) → @LE.le Real Real.instLE (ec83087_6711_1g1_64 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) ec83087_6711_1g1_61) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_88 p ec83087_6711_1g1_61 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_56 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_56 p) ec83087_6711_1g1_57)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_56 p) ec83087_6711_1g1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_56 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_56 p) → @LE.le Real Real.instLE (ec83087_6711_1g1_56 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_56 p) ec83087_6711_1g1_57) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_6711_1g1_56 p) ec83087_6711_1g1_57 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_56 p) ec83087_6711_1g1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_56 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_294 p).2.1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6711_1g1_64 p) ec83087_6711_1g1_61)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6711_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_64 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_293 p).2.1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_329 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_329 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p))) (And (@LT.lt Real Real.instLT (ec83087_6711_1g1_329 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_329 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p))) (@LE.le Real Real.instLE (ec83087_6711_1g1_329 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_6711_1g1_329 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_339 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_339 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p))) (And (@LT.lt Real Real.instLT (ec83087_6711_1g1_339 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_339 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p))) (@LE.le Real Real.instLE (ec83087_6711_1g1_339 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_6711_1g1_339 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_329 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p))) (And (@LT.lt Real Real.instLT (ec83087_6711_1g1_329 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_329 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p))) (@LE.le Real Real.instLE (ec83087_6711_1g1_329 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_349 p).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_339 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p))) (And (@LT.lt Real Real.instLT (ec83087_6711_1g1_339 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6711_1g1_339 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p))) (@LE.le Real Real.instLE (ec83087_6711_1g1_339 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_356 p).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_339 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_356 p).1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_329 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_349 p).1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6711_1g1_367 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6711_1g1_367 p))) (ec83087_6711_1g1_367 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_6711_1g1_367 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6711_1g1_366 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6711_1g1_366 p))) (ec83087_6711_1g1_366 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_6711_1g1_366 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6711_1g1_366 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_396 p).1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6711_1g1_367 p))) (ec83087_6711_1g1_367 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_387 p).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6711_1g1_367 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_387 p).1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6711_1g1_372 p))) (ec83087_6711_1g1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_6711_1g1_372 p)).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6711_1g1_366 p))) (ec83087_6711_1g1_366 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_396 p).2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_449 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_6711_1g1_333 ec83087_6711_1g1_44) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_6711_1g1_44) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_6711_1g1_44) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_6711_1g1_333 ec83087_6711_1g1_44 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_366 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_6711_1g1_366 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_6711_1g1_56 p) ec83087_6711_1g1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hP hm hL in
private theorem ec83087_6711_1g1_534 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 ec83087_6711_1g1_109 ec83087_6711_1g1_481 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481

omit fit hP hm hL in
private theorem ec83087_6711_1g1_535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481

omit fit hP hm hL in
private theorem ec83087_6711_1g1_537 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481

omit fit hP hm hL in
private theorem ec83087_6711_1g1_538 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481

omit fit hP hm hL in
private theorem ec83087_6711_1g1_543 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_536 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6711_1g1_536

omit fit hP hm hL in
private theorem ec83087_6711_1g1_544 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6711_1g1_536

omit fit hP hm hL in
private theorem ec83087_6711_1g1_547 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_536 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_536 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6711_1g1_536

omit fit hP hm hL in
private theorem ec83087_6711_1g1_559 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520

omit fit hP hm hL in
private theorem ec83087_6711_1g1_564 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520 ec83087_6711_1g1_60 ec83087_6711_1g1_520 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520

omit fit hP hm hL in
private theorem ec83087_6711_1g1_565 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520

omit fit hP hm hL in
private theorem ec83087_6711_1g1_566 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_562 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6711_1g1_562

omit fit hP hm hL in
private theorem ec83087_6711_1g1_570 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_562 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6711_1g1_562

omit fit hP hm hL in
private theorem ec83087_6711_1g1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_380 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_6711_1g1_398 p) (ec83087_6711_1g1_35 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_380 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_6711_1g1_380 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_6711_1g1_35 p) (ec83087_6711_1g1_398 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_627 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561

omit fit hP hm hL in
private theorem ec83087_6711_1g1_628 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561

omit fit hP hm hL in
private theorem ec83087_6711_1g1_629 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561

omit fit hP hm hL in
private theorem ec83087_6711_1g1_630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 ec83087_6711_1g1_146 ec83087_6711_1g1_561 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561

omit fit hP hm hL in
private theorem ec83087_6711_1g1_636 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6711_1g1_626

omit fit hP hm hL in
private theorem ec83087_6711_1g1_637 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6711_1g1_626

omit fit hP hm hL in
private theorem ec83087_6711_1g1_638 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_626 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_626 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6711_1g1_626

omit fit hP hm hL in
private theorem ec83087_6711_1g1_639 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_626 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_626 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_626 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6711_1g1_626

omit fit hP hm hL in
private theorem ec83087_6711_1g1_640 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_626 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6711_1g1_626

omit fit hP hm hL in
private theorem ec83087_6711_1g1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_390 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_56 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_6711_1g1_390 p) (ec83087_6711_1g1_56 p) (ec83087_6711_1g1_3 p) (ec83087_6711_1g1_400 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_644 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583

omit fit hP hm hL in
private theorem ec83087_6711_1g1_646 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584

omit fit hP hm hL in
private theorem ec83087_6711_1g1_648 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583

omit fit hP hm hL in
private theorem ec83087_6711_1g1_650 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 ec83087_6711_1g1_90 ec83087_6711_1g1_583 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583

omit fit hP hm hL in
private theorem ec83087_6711_1g1_652 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583

omit fit hP hm hL in
private theorem ec83087_6711_1g1_653 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584

omit fit hP hm hL in
private theorem ec83087_6711_1g1_654 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584

omit fit hP hm hL in
private theorem ec83087_6711_1g1_656 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 ec83087_6711_1g1_98 ec83087_6711_1g1_584 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584

omit fit hP hm hL in
private theorem ec83087_6711_1g1_659 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_645 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_645 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6711_1g1_645

omit fit hP hm hL in
private theorem ec83087_6711_1g1_660 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_645 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6711_1g1_645

omit fit hP hm hL in
private theorem ec83087_6711_1g1_661 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_649 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_649 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6711_1g1_649

omit fit hP hm hL in
private theorem ec83087_6711_1g1_662 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6711_1g1_645

omit fit hP hm hL in
private theorem ec83087_6711_1g1_663 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_649 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_649 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6711_1g1_649

omit fit hP hm hL in
private theorem ec83087_6711_1g1_664 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604

omit fit hP hm hL in
private theorem ec83087_6711_1g1_665 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604 ec83087_6711_1g1_66 ec83087_6711_1g1_604 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604

omit fit hP hm hL in
private theorem ec83087_6711_1g1_669 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604

omit fit hP hm hL in
private theorem ec83087_6711_1g1_677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_101 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_101 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_678 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_678 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_678 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_678 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_678 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_678 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_678 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_678 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_678 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_713 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_76) ec83087_6711_1g1_187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6711_1g1_76)) (Nat.mul n ec83087_6711_1g1_187) :=
  ec83087_6711_1g1_636 ec83087_6711_1g1_76 ec83087_6711_1g1_187

omit fit hP hm hL in
private theorem ec83087_6711_1g1_715 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687 ec83087_6711_1g1_97 ec83087_6711_1g1_687 :=
  ec83087_6711_1g1_143 ec83087_6711_1g1_687

omit fit hP hm hL in
private theorem ec83087_6711_1g1_716 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687 d t :=
  ec83087_6711_1g1_149 ec83087_6711_1g1_687

omit fit hP hm hL in
private theorem ec83087_6711_1g1_717 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_97 d) :=
  ec83087_6711_1g1_175 ec83087_6711_1g1_687

omit fit hP hm hL in
private theorem ec83087_6711_1g1_718 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_97 d) :=
  ec83087_6711_1g1_156 ec83087_6711_1g1_687

omit fit hP hm hL in
private theorem ec83087_6711_1g1_720 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_714 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_714 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6711_1g1_714

omit fit hP hm hL in
private theorem ec83087_6711_1g1_722 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_714 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6711_1g1_714 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6711_1g1_714

omit fit hP hm hL in
private theorem ec83087_6711_1g1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_149 (ec83087_6711_1g1_700 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_143 (ec83087_6711_1g1_700 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_97 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_156 (ec83087_6711_1g1_700 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_97 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_175 (ec83087_6711_1g1_700 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_729 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_729 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_729 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_729 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_729 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_729 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_329 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_361 p).1 ((ec83087_6711_1g1_234 p).1 (ec83087_6711_1g1_619 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_6711_1g1_339 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6711_1g1_362 p).1 ((ec83087_6711_1g1_233 p).1 (ec83087_6711_1g1_619 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_6711_1g1_502 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_6711_1g1_368 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_368 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_6711_1g1_92 (ec83087_6711_1g1_368 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_6711_1g1_504 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_6711_1g1_365 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_365 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_6711_1g1_92 (ec83087_6711_1g1_365 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_6711_1g1_495 p) (ec83087_6711_1g1_674 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_495 p) (ec83087_6711_1g1_674 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_6711_1g1_495 p) (ec83087_6711_1g1_674 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_141 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_141 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_773 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_773 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_773 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_773 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_773 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_773 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_773 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_773 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_773 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_773 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_773 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_800 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 ec83087_6711_1g1_48 ec83087_6711_1g1_344 :=
  ec83087_6711_1g1_538 ec83087_6711_1g1_48 ec83087_6711_1g1_38 ec83087_6711_1g1_344 ec83087_6711_1g1_534

omit fit hP hm hL in
private theorem ec83087_6711_1g1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_58 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_58 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_819 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520 ec83087_6711_1g1_32 ec83087_6711_1g1_209 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520 ec83087_6711_1g1_32 ec83087_6711_1g1_348 ec83087_6711_1g1_209 ec83087_6711_1g1_564

omit fit hP hm hL in
private theorem ec83087_6711_1g1_843 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 ec83087_6711_1g1_114 ec83087_6711_1g1_480 :=
  ec83087_6711_1g1_628 ec83087_6711_1g1_114 ec83087_6711_1g1_40 ec83087_6711_1g1_480 ec83087_6711_1g1_630

omit fit hP hm hL in
private theorem ec83087_6711_1g1_844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_504 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_767 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_502 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_765 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_6711_1g1_674 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec83087_6711_1g1_495 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_495 p) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_6711_1g1_325 (ec83087_6711_1g1_495 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 ec83087_6711_1g1_51 ec83087_6711_1g1_521 :=
  ec83087_6711_1g1_654 ec83087_6711_1g1_51 ec83087_6711_1g1_38 ec83087_6711_1g1_521 ec83087_6711_1g1_656

omit fit hP hm hL in
private theorem ec83087_6711_1g1_855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 ec83087_6711_1g1_50 ec83087_6711_1g1_515 :=
  ec83087_6711_1g1_648 ec83087_6711_1g1_50 ec83087_6711_1g1_40 ec83087_6711_1g1_515 ec83087_6711_1g1_650

omit fit hP hm hL in
private theorem ec83087_6711_1g1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_6711_1g1_791 p) (ec83087_6711_1g1_674 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_791 p) (ec83087_6711_1g1_674 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_6711_1g1_791 p) (ec83087_6711_1g1_674 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 ec83087_6711_1g1_22 ec83087_6711_1g1_205 :=
  ec83087_6711_1g1_538 ec83087_6711_1g1_22 ec83087_6711_1g1_36 ec83087_6711_1g1_205 ec83087_6711_1g1_800

omit fit hP hm hL in
private theorem ec83087_6711_1g1_867 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604 ec83087_6711_1g1_1 ec83087_6711_1g1_216 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604 ec83087_6711_1g1_1 ec83087_6711_1g1_509 ec83087_6711_1g1_216 ec83087_6711_1g1_665

omit fit hP hm hL in
private theorem ec83087_6711_1g1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) ec83087_6711_1g1_63 (ec83087_6711_1g1_540 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_681 p ec83087_6711_1g1_63 (ec83087_6711_1g1_100 p) (ec83087_6711_1g1_540 p) (ec83087_6711_1g1_679 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_888 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687 ec83087_6711_1g1_53 ec83087_6711_1g1_341 :=
  ec83087_6711_1g1_716 ec83087_6711_1g1_53 ec83087_6711_1g1_525 ec83087_6711_1g1_341 ec83087_6711_1g1_715

omit fit hP hm hL in
private theorem ec83087_6711_1g1_891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) ec83087_6711_1g1_53 ec83087_6711_1g1_622 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_726 p ec83087_6711_1g1_53 (ec83087_6711_1g1_100 p) ec83087_6711_1g1_622 (ec83087_6711_1g1_728 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_179 (ec83087_6711_1g1_889 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_110 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_139 (ec83087_6711_1g1_889 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_167 (ec83087_6711_1g1_889 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_110 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_147 (ec83087_6711_1g1_889 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_896 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_896 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_896 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_896 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_896 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_896 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_903 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 ec83087_6711_1g1_70 ec83087_6711_1g1_343 :=
  ec83087_6711_1g1_628 ec83087_6711_1g1_70 ec83087_6711_1g1_36 ec83087_6711_1g1_343 ec83087_6711_1g1_843

omit fit hP hm hL in
private theorem ec83087_6711_1g1_905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_674 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_674 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_674 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_908 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 ec83087_6711_1g1_24 ec83087_6711_1g1_206 :=
  ec83087_6711_1g1_654 ec83087_6711_1g1_24 ec83087_6711_1g1_348 ec83087_6711_1g1_206 ec83087_6711_1g1_854

omit fit hP hm hL in
private theorem ec83087_6711_1g1_909 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 ec83087_6711_1g1_16 ec83087_6711_1g1_227 :=
  ec83087_6711_1g1_648 ec83087_6711_1g1_16 ec83087_6711_1g1_348 ec83087_6711_1g1_227 ec83087_6711_1g1_855

omit fit hP hm hL in
private theorem ec83087_6711_1g1_917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) ec83087_6711_1g1_102 ec83087_6711_1g1_602 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_772 p ec83087_6711_1g1_102 (ec83087_6711_1g1_405 p) ec83087_6711_1g1_602 (ec83087_6711_1g1_771 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) ec83087_6711_1g1_9 ec83087_6711_1g1_207 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_681 p ec83087_6711_1g1_9 (ec83087_6711_1g1_405 p) ec83087_6711_1g1_207 (ec83087_6711_1g1_874 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122222702592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122222702592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122222702592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_337 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122222702592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122222702592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122222702592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_337 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122222702592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122222702592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122222702592) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_923 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_923 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_923 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_923 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_923 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_923 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_923 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_934 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 ec83087_6711_1g1_687 ec83087_6711_1g1_14 ec83087_6711_1g1_189 :=
  ec83087_6711_1g1_716 ec83087_6711_1g1_14 ec83087_6711_1g1_42 ec83087_6711_1g1_189 ec83087_6711_1g1_888

omit fit hP hm hL in
private theorem ec83087_6711_1g1_936 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 ec83087_6711_1g1_7 ec83087_6711_1g1_222 :=
  ec83087_6711_1g1_628 ec83087_6711_1g1_7 ec83087_6711_1g1_42 ec83087_6711_1g1_222 ec83087_6711_1g1_903

omit fit hP hm hL in
private theorem ec83087_6711_1g1_938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_76) ec83087_6711_1g1_360 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6711_1g1_76)) (Nat.mul n ec83087_6711_1g1_360) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_927 p ec83087_6711_1g1_76 ec83087_6711_1g1_360

omit fit hP hm hL in
private theorem ec83087_6711_1g1_943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p) ec83087_6711_1g1_20 (ec83087_6711_1g1_691 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p) ec83087_6711_1g1_20 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_691 p) (ec83087_6711_1g1_806 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6711_1g1_97 (ec83087_6711_1g1_700 p) ec83087_6711_1g1_14 ec83087_6711_1g1_189 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_726 p ec83087_6711_1g1_14 ec83087_6711_1g1_525 ec83087_6711_1g1_189 (ec83087_6711_1g1_891 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_110 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_139 (ec83087_6711_1g1_946 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_110 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_147 (ec83087_6711_1g1_946 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_179 (ec83087_6711_1g1_946 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_167 (ec83087_6711_1g1_946 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_951 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_951 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_951 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_960 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_146 (nat_lit 1)) :=
  ec83087_6711_1g1_627 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_6711_1g1_936

omit fit hP hm hL in
private theorem ec83087_6711_1g1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) ec83087_6711_1g1_46 ec83087_6711_1g1_403 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_772 p ec83087_6711_1g1_46 ec83087_6711_1g1_348 ec83087_6711_1g1_403 (ec83087_6711_1g1_917 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_220 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_220 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_974 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_974 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_974 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6711_1g1_974 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_974 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_974 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_974 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_974 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_974 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6711_1g1_974 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166996111622167200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166996111622167200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166996111622167200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166996111622167200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166996111622167200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166996111622167200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_441 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166996111622167200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166996111622167200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166996111622167200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_441 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_986 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) ec83087_6711_1g1_76 ec83087_6711_1g1_453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6711_1g1_76) (Nat.mul n ec83087_6711_1g1_453) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_989 p ec83087_6711_1g1_76 ec83087_6711_1g1_453

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) ec83087_6711_1g1_33 ec83087_6711_1g1_196 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_772 p ec83087_6711_1g1_33 ec83087_6711_1g1_131 ec83087_6711_1g1_196 (ec83087_6711_1g1_968 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p)) ec83087_6711_1g1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_141 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_778 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_6711_1g1_1002 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) ec83087_6711_1g1_58 (ec83087_6711_1g1_871 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_894 p ec83087_6711_1g1_58 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_871 p) (ec83087_6711_1g1_892 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_276 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_274 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_274 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_276 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_1020 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1025 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1025 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6711_1g1_1025 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1020 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1020 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6711_1g1_1020 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_1025 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1020 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1020 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_1020 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1025 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1025 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_1025 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_1025 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_1020 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1025 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1025 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_1025 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_318 (ec83087_6711_1g1_901 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_318 (ec83087_6711_1g1_100 p) (ec83087_6711_1g1_901 p) (ec83087_6711_1g1_924 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_889 p) ec83087_6711_1g1_20 (ec83087_6711_1g1_799 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_894 p ec83087_6711_1g1_20 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_799 p) (ec83087_6711_1g1_1013 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) ec83087_6711_1g1_58 (ec83087_6711_1g1_919 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_954 p ec83087_6711_1g1_58 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_919 p) (ec83087_6711_1g1_953 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) ec83087_6711_1g1_161 (ec83087_6711_1g1_962 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_975 p ec83087_6711_1g1_161 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_962 p) (ec83087_6711_1g1_973 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)) (ec83087_6711_1g1_504 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_220 ec83087_6711_1g1_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_971 p ec83087_6711_1g1_161 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_962 p) (ec83087_6711_1g1_973 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_285 (ec83087_6711_1g1_880 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_285 (ec83087_6711_1g1_405 p) (ec83087_6711_1g1_880 p) (ec83087_6711_1g1_1040 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) (ec83087_6711_1g1_37 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_441 ec83087_6711_1g1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_987 p ec83087_6711_1g1_414 (ec83087_6711_1g1_37 p) (ec83087_6711_1g1_965 p) (ec83087_6711_1g1_984 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_414 (ec83087_6711_1g1_965 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_414 (ec83087_6711_1g1_37 p) (ec83087_6711_1g1_965 p) (ec83087_6711_1g1_984 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14855280471424563301205490335470000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14855280471424563301205490335470000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14855280471424563301205490335470000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14855280471424563301205490335470000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14855280471424563301205490335470000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14855280471424563301205490335470000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14855280471424563301205490335470000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14855280471424563301205490335470000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14855280471424563301205490335470000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_1057 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_76 ec83087_6711_1g1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6711_1g1_76) (Nat.mul n ec83087_6711_1g1_569) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1069 p ec83087_6711_1g1_76 ec83087_6711_1g1_569

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_348 ec83087_6711_1g1_600 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6711_1g1_348) (Nat.mul n ec83087_6711_1g1_600) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1069 p ec83087_6711_1g1_348 ec83087_6711_1g1_600

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1074 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_509 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_6711_1g1_66 ec83087_6711_1g1_604 (Nat.add ec83087_6711_1g1_230 ec83087_6711_1g1_340) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_509 (nat_lit 0) (ec83087_6711_1g1_86 ec83087_6711_1g1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_6711_1g1_670) (ec83087_6711_1g1_669 ec83087_6711_1g1_1 ec83087_6711_1g1_509 ec83087_6711_1g1_216 ec83087_6711_1g1_665) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6711_1g1_670 ec83087_6711_1g1_230 ec83087_6711_1g1_340 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6711_1g1_670 ec83087_6711_1g1_173 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6711_1g1_670 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_76 (nat_lit 0) ec83087_6711_1g1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_6711_1g1_670) (ec83087_6711_1g1_664 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_6711_1g1_867) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6711_1g1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_6711_1g1_76) ec83087_6711_1g1_509 ec83087_6711_1g1_142 ec83087_6711_1g1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6711_1g1_670 ec83087_6711_1g1_76 ec83087_6711_1g1_107 (nat_lit 10000000000) (ec83087_6711_1g1_669 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_6711_1g1_867)) (ec83087_6711_1g1_664 ec83087_6711_1g1_1 ec83087_6711_1g1_509 ec83087_6711_1g1_216 ec83087_6711_1g1_665) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_6711_1g1_509 ec83087_6711_1g1_76 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_6711_1g1_449)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_6711_1g1_110 (ec83087_6711_1g1_946 p) ec83087_6711_1g1_20 (ec83087_6711_1g1_799 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_954 p ec83087_6711_1g1_20 (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_799 p) (ec83087_6711_1g1_1046 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)) (ec83087_6711_1g1_367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_337 ec83087_6711_1g1_261) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_922 p ec83087_6711_1g1_261 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_852 p) (ec83087_6711_1g1_1052 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_261 (ec83087_6711_1g1_852 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_261 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_852 p) (ec83087_6711_1g1_1052 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) ec83087_6711_1g1_266 (ec83087_6711_1g1_1010 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1021 p ec83087_6711_1g1_266 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_1010 p) (ec83087_6711_1g1_1026 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) ec83087_6711_1g1_267 (ec83087_6711_1g1_1009 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1022 p ec83087_6711_1g1_267 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_1009 p) (ec83087_6711_1g1_1024 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) ec83087_6711_1g1_95 (ec83087_6711_1g1_935 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_975 p ec83087_6711_1g1_95 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_935 p) (ec83087_6711_1g1_1049 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p)) (ec83087_6711_1g1_674 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_220 ec83087_6711_1g1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_971 p ec83087_6711_1g1_95 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_935 p) (ec83087_6711_1g1_1049 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_204 (ec83087_6711_1g1_814 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_204 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_814 p) (ec83087_6711_1g1_1078 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_377 (ec83087_6711_1g1_957 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_377 (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_957 p) (ec83087_6711_1g1_1055 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_145 (ec83087_6711_1g1_749 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_145 (ec83087_6711_1g1_404 p) (ec83087_6711_1g1_749 p) (ec83087_6711_1g1_1083 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) ec83087_6711_1g1_45 (ec83087_6711_1g1_829 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_975 p ec83087_6711_1g1_45 (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_829 p) (ec83087_6711_1g1_1081 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_103 (ec83087_6711_1g1_625 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_103 ec83087_6711_1g1_348 (ec83087_6711_1g1_625 p) (ec83087_6711_1g1_1085 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_355 (ec83087_6711_1g1_939 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_355 (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_939 p) (ec83087_6711_1g1_1084 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_674 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 12) ec83087_6711_1g1_58 (ec83087_6711_1g1_796 p) (Nat.add ec83087_6711_1g1_271 ec83087_6711_1g1_327) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_674 p) (nat_lit 0) (ec83087_6711_1g1_72 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6711_1g1_807 p)) (ec83087_6711_1g1_805 p (nat_lit 1) (ec83087_6711_1g1_674 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_6711_1g1_943 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_807 p) ec83087_6711_1g1_271 ec83087_6711_1g1_327 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_807 p) ec83087_6711_1g1_202 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_807 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_504 p) (nat_lit 0) ec83087_6711_1g1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_807 p)) (ec83087_6711_1g1_804 p ec83087_6711_1g1_20 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_691 p) (ec83087_6711_1g1_806 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_504 p) ((ec83087_6711_1g1_361 p).2.2.1 (ec83087_6711_1g1_6 p ec83087_6711_1g1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 35))).1) (ec83087_6711_1g1_844 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_807 p) (ec83087_6711_1g1_514 p) (ec83087_6711_1g1_674 p) ec83087_6711_1g1_221 ec83087_6711_1g1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_807 p) (ec83087_6711_1g1_504 p) ec83087_6711_1g1_172 (nat_lit 2) (ec83087_6711_1g1_805 p ec83087_6711_1g1_20 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_691 p) (ec83087_6711_1g1_806 p))) (ec83087_6711_1g1_804 p (nat_lit 1) (ec83087_6711_1g1_674 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_6711_1g1_943 p)) (ec83087_6711_1g1_851 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) ec83087_6711_1g1_223 (ec83087_6711_1g1_1003 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1021 p ec83087_6711_1g1_223 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_1003 p) (ec83087_6711_1g1_1079 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) ec83087_6711_1g1_218 (ec83087_6711_1g1_1004 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1022 p ec83087_6711_1g1_218 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_1004 p) (ec83087_6711_1g1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_69 (ec83087_6711_1g1_541 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_69 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_541 p) (ec83087_6711_1g1_1087 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) ec83087_6711_1g1_15 (ec83087_6711_1g1_797 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_975 p ec83087_6711_1g1_15 (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_797 p) (ec83087_6711_1g1_1086 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) ec83087_6711_1g1_2 ec83087_6711_1g1_213 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_925 p ec83087_6711_1g1_2 (ec83087_6711_1g1_409 p) ec83087_6711_1g1_213 (ec83087_6711_1g1_1092 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_336 (ec83087_6711_1g1_915 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_336 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_915 p) (ec83087_6711_1g1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_337 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_921 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917613988073122222702592)) (ec83087_6711_1g1_1094 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p)) ec83087_6711_1g1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_337 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_922 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917613988073122222702592)) (ec83087_6711_1g1_1094 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_542 (ec83087_6711_1g1_1053 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_542 (ec83087_6711_1g1_37 p) (ec83087_6711_1g1_1053 p) (ec83087_6711_1g1_1060 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_37 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_542) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_542 (ec83087_6711_1g1_37 p) (ec83087_6711_1g1_1053 p) (ec83087_6711_1g1_1060 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) ec83087_6711_1g1_152 (ec83087_6711_1g1_949 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1021 p ec83087_6711_1g1_152 (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_949 p) (ec83087_6711_1g1_1090 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) ec83087_6711_1g1_168 (ec83087_6711_1g1_948 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1022 p ec83087_6711_1g1_168 (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_948 p) (ec83087_6711_1g1_1091 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_309 (ec83087_6711_1g1_899 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_309 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_899 p) (ec83087_6711_1g1_1095 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_289 (ec83087_6711_1g1_879 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_289 (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_879 p) (ec83087_6711_1g1_1102 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) ec83087_6711_1g1_99 (ec83087_6711_1g1_942 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1022 p ec83087_6711_1g1_99 (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_942 p) (ec83087_6711_1g1_1101 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) ec83087_6711_1g1_104 (ec83087_6711_1g1_941 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1021 p ec83087_6711_1g1_104 (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_941 p) (ec83087_6711_1g1_1100 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_263 (ec83087_6711_1g1_846 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_263 (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_846 p) (ec83087_6711_1g1_1103 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) ec83087_6711_1g1_55 (ec83087_6711_1g1_698 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1021 p ec83087_6711_1g1_55 (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_698 p) (ec83087_6711_1g1_1105 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) ec83087_6711_1g1_59 (ec83087_6711_1g1_696 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1022 p ec83087_6711_1g1_59 (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_696 p) (ec83087_6711_1g1_1104 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)) (ec83087_6711_1g1_906 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_276 ec83087_6711_1g1_59) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1019 p ec83087_6711_1g1_59 (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_696 p) (ec83087_6711_1g1_1104 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_210 (ec83087_6711_1g1_828 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_210 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_828 p) (ec83087_6711_1g1_1106 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_159 (ec83087_6711_1g1_785 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_159 (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_785 p) (ec83087_6711_1g1_1110 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_366 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_528) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_528 (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_1051 p) (ec83087_6711_1g1_1098 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_528 (ec83087_6711_1g1_1051 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_528 (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_1051 p) (ec83087_6711_1g1_1098 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) ec83087_6711_1g1_26 (ec83087_6711_1g1_442 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1021 p ec83087_6711_1g1_26 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_442 p) (ec83087_6711_1g1_1107 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) ec83087_6711_1g1_8 (ec83087_6711_1g1_429 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1022 p ec83087_6711_1g1_8 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_429 p) (ec83087_6711_1g1_1108 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_89 (ec83087_6711_1g1_702 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_89 (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_702 p) (ec83087_6711_1g1_1111 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p)) (ec83087_6711_1g1_365 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_274 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1023 p (nat_lit 1) (ec83087_6711_1g1_365 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec83087_6711_1g1_1114 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_43 ec83087_6711_1g1_518 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_43 (ec83087_6711_1g1_406 p) ec83087_6711_1g1_518 (ec83087_6711_1g1_1116 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) ec83087_6711_1g1_27 ec83087_6711_1g1_215 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_985 p ec83087_6711_1g1_27 ec83087_6711_1g1_348 ec83087_6711_1g1_215 (ec83087_6711_1g1_1118 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) ec83087_6711_1g1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_441 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_987 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166996111622167200)) (ec83087_6711_1g1_1119 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_869 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_519) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_519 (ec83087_6711_1g1_869 p) (ec83087_6711_1g1_1047 p) (ec83087_6711_1g1_1113 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_519 (ec83087_6711_1g1_1047 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_519 (ec83087_6711_1g1_869 p) (ec83087_6711_1g1_1047 p) (ec83087_6711_1g1_1113 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_869 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_519) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_519 (ec83087_6711_1g1_869 p) (ec83087_6711_1g1_1047 p) (ec83087_6711_1g1_1113 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_626 (Nat.add ec83087_6711_1g1_510 ec83087_6711_1g1_756) (Bool.or Bool.true Bool.true) :=
  ec83087_6711_1g1_639 ec83087_6711_1g1_510 ec83087_6711_1g1_756 Bool.true Bool.true (ec83087_6711_1g1_638 ec83087_6711_1g1_492 Bool.true (nat_lit 12799) (ec83087_6711_1g1_640 ec83087_6711_1g1_115 ec83087_6711_1g1_84 ec83087_6711_1g1_242 ec83087_6711_1g1_328 (ec83087_6711_1g1_713 (nat_lit 69) ec83087_6711_1g1_960) (ec83087_6711_1g1_637 ec83087_6711_1g1_40 ec83087_6711_1g1_305 (nat_lit 100) (ec83087_6711_1g1_629 ec83087_6711_1g1_114 ec83087_6711_1g1_40 ec83087_6711_1g1_480 ec83087_6711_1g1_630)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_6711_1g1_90 ec83087_6711_1g1_583 (Nat.add ec83087_6711_1g1_422 ec83087_6711_1g1_448) ec83087_6711_1g1_115 ec83087_6711_1g1_84 (Nat.mul (nat_lit 69) ec83087_6711_1g1_153) (Nat.mul (nat_lit 100) ec83087_6711_1g1_235) (ec83087_6711_1g1_661 ec83087_6711_1g1_76 ec83087_6711_1g1_153 (nat_lit 69) (ec83087_6711_1g1_652 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_6711_1g1_909)) (ec83087_6711_1g1_663 ec83087_6711_1g1_40 ec83087_6711_1g1_235 (nat_lit 100) (ec83087_6711_1g1_644 ec83087_6711_1g1_50 ec83087_6711_1g1_40 ec83087_6711_1g1_515 ec83087_6711_1g1_650)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6711_1g1_649 ec83087_6711_1g1_422 ec83087_6711_1g1_448 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6711_1g1_649 ec83087_6711_1g1_115 ec83087_6711_1g1_388 ec83087_6711_1g1_192 ec83087_6711_1g1_244 (ec83087_6711_1g1_663 ec83087_6711_1g1_76 ec83087_6711_1g1_160 (nat_lit 69) (ec83087_6711_1g1_644 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_6711_1g1_909)) (ec83087_6711_1g1_661 ec83087_6711_1g1_348 ec83087_6711_1g1_219 (nat_lit 100) (ec83087_6711_1g1_652 ec83087_6711_1g1_16 ec83087_6711_1g1_348 ec83087_6711_1g1_227 ec83087_6711_1g1_855)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6711_1g1_649 ec83087_6711_1g1_410 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6711_1g1_649 ec83087_6711_1g1_348 ec83087_6711_1g1_40 ec83087_6711_1g1_185 ec83087_6711_1g1_241 (ec83087_6711_1g1_644 ec83087_6711_1g1_16 ec83087_6711_1g1_348 ec83087_6711_1g1_227 ec83087_6711_1g1_855) (ec83087_6711_1g1_652 ec83087_6711_1g1_50 ec83087_6711_1g1_40 ec83087_6711_1g1_515 ec83087_6711_1g1_650) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_6711_1g1_639 ec83087_6711_1g1_497 ec83087_6711_1g1_603 Bool.true Bool.false (ec83087_6711_1g1_638 ec83087_6711_1g1_469 Bool.true (nat_lit 99) (ec83087_6711_1g1_640 ec83087_6711_1g1_127 ec83087_6711_1g1_77 ec83087_6711_1g1_249 ec83087_6711_1g1_316 (ec83087_6711_1g1_713 (nat_lit 20493) ec83087_6711_1g1_960) (ec83087_6711_1g1_637 ec83087_6711_1g1_36 ec83087_6711_1g1_277 (nat_lit 1280) (ec83087_6711_1g1_629 ec83087_6711_1g1_70 ec83087_6711_1g1_36 ec83087_6711_1g1_343 ec83087_6711_1g1_843)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_6711_1g1_109 ec83087_6711_1g1_481 (Nat.add ec83087_6711_1g1_463 ec83087_6711_1g1_465) ec83087_6711_1g1_127 ec83087_6711_1g1_77 (Nat.mul (nat_lit 20493) ec83087_6711_1g1_155) (Nat.mul (nat_lit 1280) ec83087_6711_1g1_224) (ec83087_6711_1g1_543 ec83087_6711_1g1_76 ec83087_6711_1g1_155 (nat_lit 20493) (ec83087_6711_1g1_535 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_6711_1g1_864)) (ec83087_6711_1g1_544 ec83087_6711_1g1_36 ec83087_6711_1g1_224 (nat_lit 1280) (ec83087_6711_1g1_537 ec83087_6711_1g1_22 ec83087_6711_1g1_36 ec83087_6711_1g1_205 ec83087_6711_1g1_800)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6711_1g1_536 ec83087_6711_1g1_463 ec83087_6711_1g1_465 Bool.true Bool.false (ec83087_6711_1g1_547 ec83087_6711_1g1_430 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6711_1g1_536 ec83087_6711_1g1_127 ec83087_6711_1g1_82 ec83087_6711_1g1_184 ec83087_6711_1g1_282 (ec83087_6711_1g1_544 ec83087_6711_1g1_76 ec83087_6711_1g1_176 (nat_lit 20493) (ec83087_6711_1g1_537 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_6711_1g1_864)) (ec83087_6711_1g1_543 ec83087_6711_1g1_38 ec83087_6711_1g1_236 (nat_lit 12800) (ec83087_6711_1g1_535 ec83087_6711_1g1_48 ec83087_6711_1g1_38 ec83087_6711_1g1_344 ec83087_6711_1g1_534)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_6711_1g1_98 ec83087_6711_1g1_584 (Nat.add ec83087_6711_1g1_444 ec83087_6711_1g1_482) ec83087_6711_1g1_127 ec83087_6711_1g1_82 (Nat.mul (nat_lit 20493) ec83087_6711_1g1_169) (Nat.mul (nat_lit 12800) ec83087_6711_1g1_252) (ec83087_6711_1g1_660 ec83087_6711_1g1_76 ec83087_6711_1g1_169 (nat_lit 20493) (ec83087_6711_1g1_653 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_6711_1g1_908)) (ec83087_6711_1g1_662 ec83087_6711_1g1_38 ec83087_6711_1g1_252 (nat_lit 12800) (ec83087_6711_1g1_646 ec83087_6711_1g1_51 ec83087_6711_1g1_38 ec83087_6711_1g1_521 ec83087_6711_1g1_656)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6711_1g1_645 ec83087_6711_1g1_444 ec83087_6711_1g1_482 Bool.true Bool.false (ec83087_6711_1g1_659 ec83087_6711_1g1_421 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6711_1g1_645 ec83087_6711_1g1_115 ec83087_6711_1g1_388 ec83087_6711_1g1_217 ec83087_6711_1g1_268 (ec83087_6711_1g1_662 ec83087_6711_1g1_76 ec83087_6711_1g1_164 (nat_lit 69) (ec83087_6711_1g1_646 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_6711_1g1_908)) (ec83087_6711_1g1_660 ec83087_6711_1g1_348 ec83087_6711_1g1_211 (nat_lit 100) (ec83087_6711_1g1_653 ec83087_6711_1g1_24 ec83087_6711_1g1_348 ec83087_6711_1g1_206 ec83087_6711_1g1_854)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_6711_1g1_659 ec83087_6711_1g1_457 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_6711_1g1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_6711_1g1_348) ec83087_6711_1g1_85 ec83087_6711_1g1_259 ec83087_6711_1g1_287 (ec83087_6711_1g1_662 ec83087_6711_1g1_348 ec83087_6711_1g1_198 (nat_lit 594) (ec83087_6711_1g1_646 ec83087_6711_1g1_24 ec83087_6711_1g1_348 ec83087_6711_1g1_206 ec83087_6711_1g1_854)) (ec83087_6711_1g1_660 ec83087_6711_1g1_38 ec83087_6711_1g1_239 (nat_lit 256) (ec83087_6711_1g1_653 ec83087_6711_1g1_51 ec83087_6711_1g1_38 ec83087_6711_1g1_521 ec83087_6711_1g1_656)) ec83087_6711_1g1_231.1)))))) (ec83087_6711_1g1_547 ec83087_6711_1g1_440 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6711_1g1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_6711_1g1_38) ec83087_6711_1g1_36 ec83087_6711_1g1_278 ec83087_6711_1g1_200 (ec83087_6711_1g1_544 ec83087_6711_1g1_38 ec83087_6711_1g1_245 (nat_lit 10) (ec83087_6711_1g1_537 ec83087_6711_1g1_48 ec83087_6711_1g1_38 ec83087_6711_1g1_344 ec83087_6711_1g1_534)) (ec83087_6711_1g1_535 ec83087_6711_1g1_22 ec83087_6711_1g1_36 ec83087_6711_1g1_205 ec83087_6711_1g1_800) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec83087_6711_1g1_638 ec83087_6711_1g1_586 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6711_1g1_626 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_6711_1g1_73 ec83087_6711_1g1_36) ec83087_6711_1g1_42 ec83087_6711_1g1_505 ec83087_6711_1g1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_6711_1g1_626 ec83087_6711_1g1_73 ec83087_6711_1g1_36 ec83087_6711_1g1_334 ec83087_6711_1g1_281 (ec83087_6711_1g1_636 ec83087_6711_1g1_40 ec83087_6711_1g1_308 (nat_lit 10) (ec83087_6711_1g1_627 ec83087_6711_1g1_114 ec83087_6711_1g1_40 ec83087_6711_1g1_480 ec83087_6711_1g1_630)) (ec83087_6711_1g1_627 ec83087_6711_1g1_70 ec83087_6711_1g1_36 ec83087_6711_1g1_343 ec83087_6711_1g1_843)) (ec83087_6711_1g1_629 ec83087_6711_1g1_7 ec83087_6711_1g1_42 ec83087_6711_1g1_222 ec83087_6711_1g1_903) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.mul (Nat.succ (nat_lit 1)) ec83087_6711_1g1_324) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1036 p ec83087_6711_1g1_324 Bool.true (nat_lit 1) (ec83087_6711_1g1_1033 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_365 p) (nat_lit 0) ec83087_6711_1g1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_1020 p)) (ec83087_6711_1g1_1117 p) (ec83087_6711_1g1_761 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_635 ec83087_6711_1g1_507) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_991 p (ec83087_6711_1g1_81 p) (ec83087_6711_1g1_359 p) ec83087_6711_1g1_635 ec83087_6711_1g1_507 (ec83087_6711_1g1_992 p (ec83087_6711_1g1_37 p) ec83087_6711_1g1_612 (nat_lit 70) (ec83087_6711_1g1_988 p ec83087_6711_1g1_414 (ec83087_6711_1g1_37 p) (ec83087_6711_1g1_965 p) (ec83087_6711_1g1_984 p))) (ec83087_6711_1g1_987 p ec83087_6711_1g1_89 (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_702 p) (ec83087_6711_1g1_1111 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add (nat_lit 0) ec83087_6711_1g1_453) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_995 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_76 (nat_lit 0) ec83087_6711_1g1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_986 p)) (ec83087_6711_1g1_1120 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add (nat_lit 0) ec83087_6711_1g1_453) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1127 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_635 ec83087_6711_1g1_507) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1126 p (ec83087_6711_1g1_269 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_859 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add ec83087_6711_1g1_307 ec83087_6711_1g1_485) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_978 p (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_859 p) ec83087_6711_1g1_307 ec83087_6711_1g1_485 (ec83087_6711_1g1_972 p ec83087_6711_1g1_45 (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_829 p) (ec83087_6711_1g1_1081 p)) (ec83087_6711_1g1_980 p (ec83087_6711_1g1_791 p) (ec83087_6711_1g1_674 p) ec83087_6711_1g1_262 ec83087_6711_1g1_331 (ec83087_6711_1g1_971 p (nat_lit 1) (ec83087_6711_1g1_791 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec83087_6711_1g1_1093 p)) (ec83087_6711_1g1_1082 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (ec83087_6711_1g1_367 p) ec83087_6711_1g1_579 → @LT.lt Real Real.instLT ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_479 ec83087_6711_1g1_579) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_995 p ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) ec83087_6711_1g1_479 ec83087_6711_1g1_579 (ec83087_6711_1g1_992 p ec83087_6711_1g1_76 ec83087_6711_1g1_450 (nat_lit 18446744073709551616) (ec83087_6711_1g1_988 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166996111622167200)) (ec83087_6711_1g1_1119 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_409 p) ec83087_6711_1g1_394) (ec83087_6711_1g1_404 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_617 ec83087_6711_1g1_452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_930 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_409 p) ec83087_6711_1g1_394) (ec83087_6711_1g1_404 p) ec83087_6711_1g1_617 ec83087_6711_1g1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_6711_1g1_923 p) (ec83087_6711_1g1_409 p) ec83087_6711_1g1_394 ec83087_6711_1g1_381 ec83087_6711_1g1_451 (ec83087_6711_1g1_921 p ec83087_6711_1g1_2 (ec83087_6711_1g1_409 p) ec83087_6711_1g1_213 (ec83087_6711_1g1_1092 p)) (ec83087_6711_1g1_927 p ec83087_6711_1g1_348 ec83087_6711_1g1_438 (nat_lit 3) (ec83087_6711_1g1_921 p ec83087_6711_1g1_103 ec83087_6711_1g1_348 (ec83087_6711_1g1_625 p) (ec83087_6711_1g1_1085 p)))) (ec83087_6711_1g1_922 p ec83087_6711_1g1_145 (ec83087_6711_1g1_404 p) (ec83087_6711_1g1_749 p) (ec83087_6711_1g1_1083 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add ec83087_6711_1g1_307 ec83087_6711_1g1_485) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1130 p (ec83087_6711_1g1_858 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 12089258196146291747060711423929)) ec83087_6711_1g1_476) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_476 Bool.true (nat_lit 12089258196146291747060711423929) (ec83087_6711_1g1_1128 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_896 p) (Nat.add ec83087_6711_1g1_275 ec83087_6711_1g1_591) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_897 p ec83087_6711_1g1_275 ec83087_6711_1g1_591 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_896 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_504 p) (nat_lit 0) ec83087_6711_1g1_238 (ec83087_6711_1g1_898 p) (ec83087_6711_1g1_893 p ec83087_6711_1g1_58 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_871 p) (ec83087_6711_1g1_892 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_761 p) (ec83087_6711_1g1_844 p))) (ec83087_6711_1g1_897 p ec83087_6711_1g1_265 ec83087_6711_1g1_506 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_896 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_674 p) (nat_lit 0) ec83087_6711_1g1_190 (ec83087_6711_1g1_898 p) (ec83087_6711_1g1_893 p ec83087_6711_1g1_20 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_799 p) (ec83087_6711_1g1_1013 p)) (ec83087_6711_1g1_1089 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_896 p) (ec83087_6711_1g1_776 p) (ec83087_6711_1g1_791 p) ec83087_6711_1g1_411 ec83087_6711_1g1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_6711_1g1_896 p) (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_674 p) ec83087_6711_1g1_256 ec83087_6711_1g1_212 (ec83087_6711_1g1_895 p ec83087_6711_1g1_58 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_871 p) (ec83087_6711_1g1_892 p)) (ec83087_6711_1g1_895 p ec83087_6711_1g1_20 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_799 p) (ec83087_6711_1g1_1013 p))) (ec83087_6711_1g1_893 p (nat_lit 1) (ec83087_6711_1g1_791 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_6711_1g1_1044 p)) (ec83087_6711_1g1_769 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_6711_1g1_763) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_763 Bool.false (nat_lit 49) (ec83087_6711_1g1_1129 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_365 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_460 ec83087_6711_1g1_317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1030 p (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_365 p) ec83087_6711_1g1_460 ec83087_6711_1g1_317 (ec83087_6711_1g1_1028 p ec83087_6711_1g1_267 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_1009 p) (ec83087_6711_1g1_1024 p)) (ec83087_6711_1g1_1019 p (nat_lit 1) (ec83087_6711_1g1_365 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64)) (ec83087_6711_1g1_1115 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_365 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_458 ec83087_6711_1g1_312) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1031 p (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_365 p) ec83087_6711_1g1_458 ec83087_6711_1g1_312 (ec83087_6711_1g1_1027 p ec83087_6711_1g1_266 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_1010 p) (ec83087_6711_1g1_1026 p)) (ec83087_6711_1g1_1117 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_458 ec83087_6711_1g1_312) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1138 p (ec83087_6711_1g1_767 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_460 ec83087_6711_1g1_317) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1137 p (ec83087_6711_1g1_767 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) ec83087_6711_1g1_552 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_371 ec83087_6711_1g1_552) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1029 p ec83087_6711_1g1_371 ec83087_6711_1g1_552 Bool.true Bool.true (ec83087_6711_1g1_1125 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1142 :
    @LT.lt Real Real.instLT ec83087_6711_1g1_133 ec83087_6711_1g1_80 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_6711_1g1_146 ec83087_6711_1g1_561 (Nat.add ec83087_6711_1g1_510 ec83087_6711_1g1_756) ec83087_6711_1g1_133 ec83087_6711_1g1_80 (Nat.mul (nat_lit 5865) ec83087_6711_1g1_195) (Nat.mul (nat_lit 256) ec83087_6711_1g1_253) (ec83087_6711_1g1_637 ec83087_6711_1g1_76 ec83087_6711_1g1_195 (nat_lit 5865) (ec83087_6711_1g1_629 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_6711_1g1_936)) (ec83087_6711_1g1_636 ec83087_6711_1g1_42 ec83087_6711_1g1_253 (nat_lit 256) (ec83087_6711_1g1_627 ec83087_6711_1g1_7 ec83087_6711_1g1_42 ec83087_6711_1g1_222 ec83087_6711_1g1_903)) (nat_lit 499) ((by decide +kernel)) ec83087_6711_1g1_1124

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_774 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_498 ec83087_6711_1g1_774) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_498 ec83087_6711_1g1_774 Bool.true Bool.false (ec83087_6711_1g1_1134 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.mul (Nat.succ (nat_lit 1)) ec83087_6711_1g1_578) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1036 p ec83087_6711_1g1_578 Bool.false (nat_lit 1) (ec83087_6711_1g1_1139 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.mul (Nat.succ (nat_lit 3)) ec83087_6711_1g1_581) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1035 p ec83087_6711_1g1_581 Bool.false (nat_lit 3) (ec83087_6711_1g1_1140 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_67) ec83087_6711_1g1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_869 p) ec83087_6711_1g1_67)) (Nat.add ec83087_6711_1g1_742 ec83087_6711_1g1_632) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_869 p) ec83087_6711_1g1_67 ec83087_6711_1g1_742 ec83087_6711_1g1_632 (ec83087_6711_1g1_1123 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_108 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_568 ec83087_6711_1g1_529) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_996 p (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_108 p) ec83087_6711_1g1_568 ec83087_6711_1g1_529 (ec83087_6711_1g1_988 p ec83087_6711_1g1_309 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_899 p) (ec83087_6711_1g1_1095 p)) (ec83087_6711_1g1_987 p ec83087_6711_1g1_210 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_828 p) (ec83087_6711_1g1_1106 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) (Nat.add ec83087_6711_1g1_275 ec83087_6711_1g1_501) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_956 p ec83087_6711_1g1_275 ec83087_6711_1g1_501 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_951 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_674 p) (nat_lit 0) ec83087_6711_1g1_238 (ec83087_6711_1g1_955 p) (ec83087_6711_1g1_950 p ec83087_6711_1g1_58 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_919 p) (ec83087_6711_1g1_953 p)) (ec83087_6711_1g1_1089 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_951 p) (ec83087_6711_1g1_859 p) (ec83087_6711_1g1_868 p) ec83087_6711_1g1_382 ec83087_6711_1g1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_6711_1g1_951 p) (ec83087_6711_1g1_791 p) (ec83087_6711_1g1_674 p) ec83087_6711_1g1_171 ec83087_6711_1g1_256 (ec83087_6711_1g1_952 p (nat_lit 1) (ec83087_6711_1g1_791 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_6711_1g1_1075 p)) (ec83087_6711_1g1_952 p ec83087_6711_1g1_58 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_919 p) (ec83087_6711_1g1_953 p))) (ec83087_6711_1g1_950 p ec83087_6711_1g1_20 (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_799 p) (ec83087_6711_1g1_1046 p)) (ec83087_6711_1g1_858 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_568 ec83087_6711_1g1_529) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1147 p (ec83087_6711_1g1_642 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_714 (Nat.add ec83087_6711_1g1_193 ec83087_6711_1g1_264) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6711_1g1_714 ec83087_6711_1g1_133 ec83087_6711_1g1_80 ec83087_6711_1g1_193 ec83087_6711_1g1_264 (ec83087_6711_1g1_720 ec83087_6711_1g1_76 ec83087_6711_1g1_148 (nat_lit 5865) (ec83087_6711_1g1_717 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_6711_1g1_934)) (ec83087_6711_1g1_722 ec83087_6711_1g1_42 ec83087_6711_1g1_214 (nat_lit 256) (ec83087_6711_1g1_718 ec83087_6711_1g1_14 ec83087_6711_1g1_42 ec83087_6711_1g1_189 ec83087_6711_1g1_888)) ec83087_6711_1g1_1142

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_714 ec83087_6711_1g1_446 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_714 (Nat.add ec83087_6711_1g1_423 ec83087_6711_1g1_446) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6711_1g1_714 ec83087_6711_1g1_423 ec83087_6711_1g1_446 Bool.true Bool.false ec83087_6711_1g1_1150

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1152 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 655359999999)) ec83087_6711_1g1_750) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_750 Bool.false (nat_lit 655359999999) (ec83087_6711_1g1_1149 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_370 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_554 ec83087_6711_1g1_549) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_991 p (ec83087_6711_1g1_370 p) (ec83087_6711_1g1_408 p) ec83087_6711_1g1_554 ec83087_6711_1g1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_6711_1g1_986 p) (ec83087_6711_1g1_354 p) ec83087_6711_1g1_554 (ec83087_6711_1g1_987 p ec83087_6711_1g1_289 (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_879 p) (ec83087_6711_1g1_1102 p))) (ec83087_6711_1g1_987 p ec83087_6711_1g1_263 (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_846 p) (ec83087_6711_1g1_1103 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_554 ec83087_6711_1g1_549) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1153 p (ec83087_6711_1g1_363 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) ec83087_6711_1g1_555 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_593 ec83087_6711_1g1_555) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1032 p ec83087_6711_1g1_593 ec83087_6711_1g1_555 Bool.false Bool.true (ec83087_6711_1g1_1145 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1156 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_508 (ec83087_6711_1g1_1045 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_508 (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_1045 p) (ec83087_6711_1g1_1122 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_508 (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_1045 p) (ec83087_6711_1g1_1122 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_508 (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_1045 p) (ec83087_6711_1g1_1122 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_366 p) ec83087_6711_1g1_118) (Nat.add ec83087_6711_1g1_596 ec83087_6711_1g1_477) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_990 p (ec83087_6711_1g1_366 p) ec83087_6711_1g1_118 ec83087_6711_1g1_596 ec83087_6711_1g1_477 (ec83087_6711_1g1_987 p ec83087_6711_1g1_377 (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_957 p) (ec83087_6711_1g1_1055 p)) (ec83087_6711_1g1_999 p (nat_lit 1048576) (ec83087_6711_1g1_1120 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_791 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_170 (ec83087_6711_1g1_889 p) (ec83087_6711_1g1_298 ec83087_6711_1g1_591) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_791 p) (nat_lit 0) ec83087_6711_1g1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6711_1g1_896 p)) (ec83087_6711_1g1_895 p (nat_lit 1) (ec83087_6711_1g1_791 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_6711_1g1_1044 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_6711_1g1_1135 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_621 ec83087_6711_1g1_710) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_928 p ec83087_6711_1g1_621 ec83087_6711_1g1_710 Bool.false Bool.false (ec83087_6711_1g1_926 p ec83087_6711_1g1_598 Bool.false (nat_lit 9830399) (ec83087_6711_1g1_932 p (ec83087_6711_1g1_137 p) (ec83087_6711_1g1_409 p) ec83087_6711_1g1_443 ec83087_6711_1g1_378 (ec83087_6711_1g1_927 p (ec83087_6711_1g1_108 p) ec83087_6711_1g1_415 (nat_lit 10000) (ec83087_6711_1g1_921 p ec83087_6711_1g1_69 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_541 p) (ec83087_6711_1g1_1087 p))) (ec83087_6711_1g1_922 p ec83087_6711_1g1_2 (ec83087_6711_1g1_409 p) ec83087_6711_1g1_213 (ec83087_6711_1g1_1092 p)) (ec83087_6711_1g1_301 p))) (ec83087_6711_1g1_926 p ec83087_6711_1g1_703 Bool.false (nat_lit 9830399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6711_1g1_923 p) (ec83087_6711_1g1_404 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_6711_1g1_100 p)) ec83087_6711_1g1_454 ec83087_6711_1g1_527 (ec83087_6711_1g1_921 p ec83087_6711_1g1_145 (ec83087_6711_1g1_404 p) (ec83087_6711_1g1_749 p) (ec83087_6711_1g1_1083 p)) (ec83087_6711_1g1_931 p (ec83087_6711_1g1_100 p) ec83087_6711_1g1_524 (nat_lit 2) (ec83087_6711_1g1_922 p ec83087_6711_1g1_318 (ec83087_6711_1g1_100 p) (ec83087_6711_1g1_901 p) (ec83087_6711_1g1_924 p))) (ec83087_6711_1g1_88 p ec83087_6711_1g1_47 ((by decide +kernel))).2.2.1))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_6711_1g1_751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_751 Bool.false (nat_lit 49) (ec83087_6711_1g1_1154 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6711_1g1_714 (Nat.add ec83087_6711_1g1_423 ec83087_6711_1g1_446) (Bool.or Bool.true Bool.false) :=
  ec83087_6711_1g1_1151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6711_1g1_714 ec83087_6711_1g1_419 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6711_1g1_714 ec83087_6711_1g1_42 ec83087_6711_1g1_525 ec83087_6711_1g1_191 ec83087_6711_1g1_248 (ec83087_6711_1g1_717 ec83087_6711_1g1_14 ec83087_6711_1g1_42 ec83087_6711_1g1_189 ec83087_6711_1g1_888) (ec83087_6711_1g1_718 ec83087_6711_1g1_53 ec83087_6711_1g1_525 ec83087_6711_1g1_341 ec83087_6711_1g1_715) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_6711_1g1_509 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_6711_1g1_449)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_798 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_759 ec83087_6711_1g1_798) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_759 ec83087_6711_1g1_798 Bool.false Bool.false (ec83087_6711_1g1_1152 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_372 p)) (ec83087_6711_1g1_560 ec83087_6711_1g1_304) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (Nat.add (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) (Nat.mul (Nat.succ n) (Nat.add (ec83087_6711_1g1_560 ec83087_6711_1g1_304) (Nat.mul (nat_lit 8) ec83087_6711_1g1_746))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_6711_1g1_366 p)) (ec83087_6711_1g1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_6711_1g1_366 p)) (ec83087_6711_1g1_372 p) (Nat.mul (nat_lit 8) ec83087_6711_1g1_746) (ec83087_6711_1g1_560 ec83087_6711_1g1_304) (ec83087_6711_1g1_1069 p (ec83087_6711_1g1_366 p) ec83087_6711_1g1_746 (nat_lit 8) (ec83087_6711_1g1_1112 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 64) ec83087_6711_1g1_276 (Nat.add (Nat.add ec83087_6711_1g1_861 ec83087_6711_1g1_849) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec83087_6711_1g1_417) ec83087_6711_1g1_352)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)) (Nat.add ec83087_6711_1g1_861 ec83087_6711_1g1_849) s → @LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_6711_1g1_876 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p) (Nat.add ec83087_6711_1g1_861 ec83087_6711_1g1_849) (ec83087_6711_1g1_906 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_6711_1g1_876 p)) ec83087_6711_1g1_352 (Nat.mul (nat_lit 2) ec83087_6711_1g1_417) (ec83087_6711_1g1_1109 p) (ec83087_6711_1g1_1037 p (ec83087_6711_1g1_876 p) ec83087_6711_1g1_417 (nat_lit 2) (ec83087_6711_1g1_1028 p ec83087_6711_1g1_168 (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_948 p) (ec83087_6711_1g1_1091 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 64) ec83087_6711_1g1_276 (Nat.add (Nat.add ec83087_6711_1g1_861 ec83087_6711_1g1_849) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec83087_6711_1g1_417) ec83087_6711_1g1_352)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)) (Nat.add ec83087_6711_1g1_861 ec83087_6711_1g1_849) s → @LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_6711_1g1_876 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1166 p (nat_lit 0)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)) (Nat.add ec83087_6711_1g1_861 ec83087_6711_1g1_849) s → @LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_6711_1g1_876 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1167 p ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec83087_6711_1g1_276 (ec83087_6711_1g1_1015 p)) (Nat.add ec83087_6711_1g1_861 ec83087_6711_1g1_849) Bool.true → @LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_6711_1g1_876 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1168 p Bool.true

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) ec83087_6711_1g1_890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_824 ec83087_6711_1g1_890) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_928 p ec83087_6711_1g1_824 ec83087_6711_1g1_890 Bool.false Bool.true (ec83087_6711_1g1_1161 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_368 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_385 ec83087_6711_1g1_330) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_1025 p) (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_502 p) ec83087_6711_1g1_385 ec83087_6711_1g1_330 (ec83087_6711_1g1_1028 p ec83087_6711_1g1_99 (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_942 p) (ec83087_6711_1g1_1101 p)) (ec83087_6711_1g1_1019 p ec83087_6711_1g1_8 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_429 p) (ec83087_6711_1g1_1108 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_368 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_376 ec83087_6711_1g1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_1020 p) (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_502 p) ec83087_6711_1g1_376 ec83087_6711_1g1_320 (ec83087_6711_1g1_1027 p ec83087_6711_1g1_104 (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_941 p) (ec83087_6711_1g1_1100 p)) (ec83087_6711_1g1_1023 p ec83087_6711_1g1_26 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_442 p) (ec83087_6711_1g1_1107 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1173 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_385 ec83087_6711_1g1_330) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1171 p (ec83087_6711_1g1_765 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_376 ec83087_6711_1g1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1172 p (ec83087_6711_1g1_765 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1175 :
    @LT.lt Real Real.instLT ec83087_6711_1g1_133 ec83087_6711_1g1_533 :=
  ec83087_6711_1g1_178 ec83087_6711_1g1_687 ec83087_6711_1g1_624 ec83087_6711_1g1_133 ec83087_6711_1g1_533 ec83087_6711_1g1_199 ec83087_6711_1g1_284 (ec83087_6711_1g1_722 ec83087_6711_1g1_76 ec83087_6711_1g1_140 (nat_lit 5865) (ec83087_6711_1g1_718 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_6711_1g1_934)) (ec83087_6711_1g1_720 ec83087_6711_1g1_525 ec83087_6711_1g1_258 (nat_lit 256) (ec83087_6711_1g1_717 ec83087_6711_1g1_53 ec83087_6711_1g1_525 ec83087_6711_1g1_341 ec83087_6711_1g1_715)) (nat_lit 0) ((by decide +kernel)) ec83087_6711_1g1_1163

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_37 p) ec83087_6711_1g1_753 → @LE.le Real Real.instLE (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_37 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_739 ec83087_6711_1g1_753) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1066 p (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_37 p) ec83087_6711_1g1_739 ec83087_6711_1g1_753 (ec83087_6711_1g1_1157 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_479 ec83087_6711_1g1_579) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1131 p (ec83087_6711_1g1_987 p ec83087_6711_1g1_336 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_915 p) (ec83087_6711_1g1_1088 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) ec83087_6711_1g1_724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_558 ec83087_6711_1g1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1029 p ec83087_6711_1g1_558 ec83087_6711_1g1_724 Bool.false Bool.false (ec83087_6711_1g1_1174 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) ec83087_6711_1g1_735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_556 ec83087_6711_1g1_735) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1032 p ec83087_6711_1g1_556 ec83087_6711_1g1_735 Bool.false Bool.false (ec83087_6711_1g1_1173 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_137 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_546 ec83087_6711_1g1_516) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_991 p (ec83087_6711_1g1_137 p) (ec83087_6711_1g1_409 p) ec83087_6711_1g1_546 ec83087_6711_1g1_516 (ec83087_6711_1g1_992 p (ec83087_6711_1g1_108 p) ec83087_6711_1g1_531 (nat_lit 10000) (ec83087_6711_1g1_988 p ec83087_6711_1g1_210 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_828 p) (ec83087_6711_1g1_1106 p))) (ec83087_6711_1g1_987 p ec83087_6711_1g1_159 (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_785 p) (ec83087_6711_1g1_1110 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_546 ec83087_6711_1g1_516) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1180 p (ec83087_6711_1g1_301 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_906 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_335 ec83087_6711_1g1_357) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1033 p (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_906 p) ec83087_6711_1g1_335 ec83087_6711_1g1_357 (ec83087_6711_1g1_1027 p ec83087_6711_1g1_26 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_442 p) (ec83087_6711_1g1_1107 p)) (ec83087_6711_1g1_1023 p ec83087_6711_1g1_55 (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_698 p) (ec83087_6711_1g1_1105 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_906 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_323 ec83087_6711_1g1_352) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1034 p (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_906 p) ec83087_6711_1g1_323 ec83087_6711_1g1_352 (ec83087_6711_1g1_1028 p ec83087_6711_1g1_8 (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_429 p) (ec83087_6711_1g1_1108 p)) (ec83087_6711_1g1_1109 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add ec83087_6711_1g1_539 ec83087_6711_1g1_634) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_976 p ec83087_6711_1g1_539 ec83087_6711_1g1_634 Bool.false Bool.false (ec83087_6711_1g1_977 p ec83087_6711_1g1_513 Bool.false (nat_lit 4) (ec83087_6711_1g1_978 p (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_365 p) ec83087_6711_1g1_346 ec83087_6711_1g1_292 (ec83087_6711_1g1_972 p ec83087_6711_1g1_161 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_962 p) (ec83087_6711_1g1_973 p)) (ec83087_6711_1g1_971 p ec83087_6711_1g1_15 (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_797 p) (ec83087_6711_1g1_1086 p)) (ec83087_6711_1g1_767 p))) (ec83087_6711_1g1_978 p (ec83087_6711_1g1_791 p) (ec83087_6711_1g1_776 p) ec83087_6711_1g1_240 ec83087_6711_1g1_545 (ec83087_6711_1g1_972 p (nat_lit 1) (ec83087_6711_1g1_791 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec83087_6711_1g1_1093 p)) (ec83087_6711_1g1_980 p (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_674 p) ec83087_6711_1g1_350 ec83087_6711_1g1_331 (ec83087_6711_1g1_1050 p) (ec83087_6711_1g1_1082 p)) (ec83087_6711_1g1_769 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_484 (ec83087_6711_1g1_1043 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_484 (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_1043 p) (ec83087_6711_1g1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_121 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_484) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_484 (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_1043 p) (ec83087_6711_1g1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_121 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_484) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_484 (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_1043 p) (ec83087_6711_1g1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_407 p) (ec83087_6711_1g1_368 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_326 ec83087_6711_1g1_384) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1034 p (ec83087_6711_1g1_407 p) (ec83087_6711_1g1_368 p) ec83087_6711_1g1_326 ec83087_6711_1g1_384 (ec83087_6711_1g1_1037 p (ec83087_6711_1g1_365 p) ec83087_6711_1g1_314 (nat_lit 4) (ec83087_6711_1g1_1028 p (nat_lit 1) (ec83087_6711_1g1_365 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64)) (ec83087_6711_1g1_1115 p))) (ec83087_6711_1g1_1019 p ec83087_6711_1g1_99 (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_942 p) (ec83087_6711_1g1_1101 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_407 p) (ec83087_6711_1g1_368 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_322 ec83087_6711_1g1_379) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1033 p (ec83087_6711_1g1_407 p) (ec83087_6711_1g1_368 p) ec83087_6711_1g1_322 ec83087_6711_1g1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_1020 p) (ec83087_6711_1g1_365 p) ec83087_6711_1g1_310 (nat_lit 4) (ec83087_6711_1g1_1027 p (nat_lit 1) (ec83087_6711_1g1_365 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec83087_6711_1g1_1114 p))) (ec83087_6711_1g1_1023 p ec83087_6711_1g1_104 (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_941 p) (ec83087_6711_1g1_1100 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_729 p) (Nat.add ec83087_6711_1g1_193 ec83087_6711_1g1_264) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_729 p) ec83087_6711_1g1_133 ec83087_6711_1g1_533 ec83087_6711_1g1_193 ec83087_6711_1g1_264 (ec83087_6711_1g1_736 p ec83087_6711_1g1_76 ec83087_6711_1g1_148 (nat_lit 5865) (ec83087_6711_1g1_731 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_6711_1g1_947 p))) (ec83087_6711_1g1_734 p ec83087_6711_1g1_525 ec83087_6711_1g1_214 (nat_lit 256) (ec83087_6711_1g1_730 p ec83087_6711_1g1_14 ec83087_6711_1g1_525 ec83087_6711_1g1_189 (ec83087_6711_1g1_891 p))) ec83087_6711_1g1_1175

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_729 p) ec83087_6711_1g1_446 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_729 p) (Nat.add ec83087_6711_1g1_423 ec83087_6711_1g1_446) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_729 p) ec83087_6711_1g1_423 ec83087_6711_1g1_446 Bool.true Bool.false (ec83087_6711_1g1_1190 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 65535999)) ec83087_6711_1g1_738) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_738 Bool.false (nat_lit 65535999) (ec83087_6711_1g1_1181 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) (Nat.add (nat_lit 0) ec83087_6711_1g1_157) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_951 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_791 p) (nat_lit 0) ec83087_6711_1g1_157 (ec83087_6711_1g1_955 p) (ec83087_6711_1g1_950 p (nat_lit 1) (ec83087_6711_1g1_791 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_6711_1g1_1075 p)) (ec83087_6711_1g1_1160 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add ec83087_6711_1g1_572 ec83087_6711_1g1_599) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_976 p ec83087_6711_1g1_572 ec83087_6711_1g1_599 Bool.false Bool.false (ec83087_6711_1g1_977 p ec83087_6711_1g1_551 Bool.false (nat_lit 1) (ec83087_6711_1g1_978 p (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_514 p) ec83087_6711_1g1_338 ec83087_6711_1g1_389 (ec83087_6711_1g1_972 p ec83087_6711_1g1_95 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_935 p) (ec83087_6711_1g1_1049 p)) (ec83087_6711_1g1_979 p (ec83087_6711_1g1_504 p) ec83087_6711_1g1_350 (nat_lit 2) (ec83087_6711_1g1_1050 p)) (ec83087_6711_1g1_851 p))) (ec83087_6711_1g1_1133 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_760 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_743 ec83087_6711_1g1_760) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_743 ec83087_6711_1g1_760 Bool.false Bool.false (ec83087_6711_1g1_1192 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) ec83087_6711_1g1_601 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) (Nat.add ec83087_6711_1g1_186 ec83087_6711_1g1_601) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_956 p ec83087_6711_1g1_186 ec83087_6711_1g1_601 Bool.true Bool.false (ec83087_6711_1g1_1193 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_369 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_486 ec83087_6711_1g1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_993 p (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_369 p) ec83087_6711_1g1_486 ec83087_6711_1g1_503 (ec83087_6711_1g1_988 p ec83087_6711_1g1_43 (ec83087_6711_1g1_406 p) ec83087_6711_1g1_518 (ec83087_6711_1g1_1116 p)) (ec83087_6711_1g1_988 p ec83087_6711_1g1_89 (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_702 p) (ec83087_6711_1g1_1111 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_486 ec83087_6711_1g1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1197 p (ec83087_6711_1g1_364 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_904 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_353 ec83087_6711_1g1_615) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1031 p (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_904 p) ec83087_6711_1g1_353 ec83087_6711_1g1_615 (ec83087_6711_1g1_1027 p ec83087_6711_1g1_55 (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_698 p) (ec83087_6711_1g1_1105 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6711_1g1_1020 p) (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_674 p) ec83087_6711_1g1_413 ec83087_6711_1g1_431 (ec83087_6711_1g1_1023 p ec83087_6711_1g1_152 (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_949 p) (ec83087_6711_1g1_1090 p)) (ec83087_6711_1g1_1023 p ec83087_6711_1g1_223 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_1003 p) (ec83087_6711_1g1_1079 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_904 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_347 ec83087_6711_1g1_608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1030 p (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_904 p) ec83087_6711_1g1_347 ec83087_6711_1g1_608 (ec83087_6711_1g1_1028 p ec83087_6711_1g1_59 (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_696 p) (ec83087_6711_1g1_1104 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6711_1g1_1025 p) (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_674 p) ec83087_6711_1g1_425 ec83087_6711_1g1_433 (ec83087_6711_1g1_1019 p ec83087_6711_1g1_168 (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_948 p) (ec83087_6711_1g1_1091 p)) (ec83087_6711_1g1_1019 p ec83087_6711_1g1_218 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_1004 p) (ec83087_6711_1g1_1080 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_418 p) ec83087_6711_1g1_667 → @LE.le Real Real.instLE (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_418 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_732 ec83087_6711_1g1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1066 p (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_418 p) ec83087_6711_1g1_732 ec83087_6711_1g1_667 (ec83087_6711_1g1_1186 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) ec83087_6711_1g1_777 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add ec83087_6711_1g1_786 ec83087_6711_1g1_777) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_976 p ec83087_6711_1g1_786 ec83087_6711_1g1_777 Bool.false Bool.false (ec83087_6711_1g1_1194 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_869 p) ec83087_6711_1g1_741 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_869 p)) (Nat.add ec83087_6711_1g1_727 ec83087_6711_1g1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1062 p (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_869 p) ec83087_6711_1g1_727 ec83087_6711_1g1_741 (ec83087_6711_1g1_1187 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_347 ec83087_6711_1g1_608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1200 p (ec83087_6711_1g1_905 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_353 ec83087_6711_1g1_615) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1199 p (ec83087_6711_1g1_905 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_6711_1g1_705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_705 Bool.false (nat_lit 49) (ec83087_6711_1g1_1198 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_641 ec83087_6711_1g1_840) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_928 p ec83087_6711_1g1_641 ec83087_6711_1g1_840 Bool.true Bool.false (ec83087_6711_1g1_926 p ec83087_6711_1g1_606 Bool.true (nat_lit 294911) (ec83087_6711_1g1_929 p ec83087_6711_1g1_115 ec83087_6711_1g1_388 ec83087_6711_1g1_375 ec83087_6711_1g1_461 (ec83087_6711_1g1_938 p (nat_lit 69) (ec83087_6711_1g1_1096 p)) (ec83087_6711_1g1_931 p ec83087_6711_1g1_348 ec83087_6711_1g1_436 (nat_lit 100) (ec83087_6711_1g1_922 p ec83087_6711_1g1_103 ec83087_6711_1g1_348 (ec83087_6711_1g1_625 p) (ec83087_6711_1g1_1085 p))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_6711_1g1_928 p ec83087_6711_1g1_701 ec83087_6711_1g1_733 Bool.false Bool.false (ec83087_6711_1g1_926 p ec83087_6711_1g1_693 Bool.false (nat_lit 98303999999) (ec83087_6711_1g1_932 p (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_420 p) ec83087_6711_1g1_488 ec83087_6711_1g1_473 (ec83087_6711_1g1_921 p ec83087_6711_1g1_261 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_852 p) (ec83087_6711_1g1_1052 p)) (ec83087_6711_1g1_922 p ec83087_6711_1g1_204 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_814 p) (ec83087_6711_1g1_1078 p)) (ec83087_6711_1g1_399 p))) (ec83087_6711_1g1_926 p ec83087_6711_1g1_719 Bool.false (nat_lit 65535) (ec83087_6711_1g1_932 p (ec83087_6711_1g1_174 p) (ec83087_6711_1g1_405 p) ec83087_6711_1g1_532 ec83087_6711_1g1_500 (ec83087_6711_1g1_927 p (ec83087_6711_1g1_100 p) ec83087_6711_1g1_523 (nat_lit 300) (ec83087_6711_1g1_921 p ec83087_6711_1g1_318 (ec83087_6711_1g1_100 p) (ec83087_6711_1g1_901 p) (ec83087_6711_1g1_924 p))) (ec83087_6711_1g1_922 p ec83087_6711_1g1_285 (ec83087_6711_1g1_405 p) (ec83087_6711_1g1_880 p) (ec83087_6711_1g1_1040 p)) (ec83087_6711_1g1_302 p))))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_474 (ec83087_6711_1g1_1041 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_474 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_1041 p) (ec83087_6711_1g1_1185 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_367 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_474 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_1041 p) (ec83087_6711_1g1_1185 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_367 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_474) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_474 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_1041 p) (ec83087_6711_1g1_1185 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.mul (Nat.succ (nat_lit 1)) ec83087_6711_1g1_721) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1035 p ec83087_6711_1g1_721 Bool.false (nat_lit 1) (ec83087_6711_1g1_1204 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_729 p) (Nat.add ec83087_6711_1g1_423 ec83087_6711_1g1_446) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1191 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6711_1g1_729 p) ec83087_6711_1g1_419 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_729 p) ec83087_6711_1g1_525 (ec83087_6711_1g1_100 p) ec83087_6711_1g1_191 ec83087_6711_1g1_248 (ec83087_6711_1g1_731 p ec83087_6711_1g1_14 ec83087_6711_1g1_525 ec83087_6711_1g1_189 (ec83087_6711_1g1_891 p)) (ec83087_6711_1g1_730 p ec83087_6711_1g1_53 (ec83087_6711_1g1_100 p) ec83087_6711_1g1_622 (ec83087_6711_1g1_728 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_6711_1g1_509 (ec83087_6711_1g1_64 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_6711_1g1_1074)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_766 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_709 ec83087_6711_1g1_766) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_709 ec83087_6711_1g1_766 Bool.false Bool.false (ec83087_6711_1g1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_986 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_406 p) ec83087_6711_1g1_395) (Nat.add ec83087_6711_1g1_493 ec83087_6711_1g1_490) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_990 p (ec83087_6711_1g1_406 p) ec83087_6711_1g1_395 ec83087_6711_1g1_493 ec83087_6711_1g1_490 (ec83087_6711_1g1_987 p ec83087_6711_1g1_43 (ec83087_6711_1g1_406 p) ec83087_6711_1g1_518 (ec83087_6711_1g1_1116 p)) (ec83087_6711_1g1_989 p ec83087_6711_1g1_348 ec83087_6711_1g1_475 (nat_lit 2) (ec83087_6711_1g1_987 p ec83087_6711_1g1_27 ec83087_6711_1g1_348 ec83087_6711_1g1_215 (ec83087_6711_1g1_1118 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_37 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_739 ec83087_6711_1g1_753) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1176 p (ec83087_6711_1g1_1099 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_739 ec83087_6711_1g1_753) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1215 p (ec83087_6711_1g1_620 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_759 ec83087_6711_1g1_798) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1164 p (ec83087_6711_1g1_997 p ec83087_6711_1g1_793 Bool.false (nat_lit 999) (ec83087_6711_1g1_996 p (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_37 p) ec83087_6711_1g1_590 ec83087_6711_1g1_610 (ec83087_6711_1g1_988 p ec83087_6711_1g1_355 (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_939 p) (ec83087_6711_1g1_1084 p)) (ec83087_6711_1g1_1054 p) (ec83087_6711_1g1_620 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_133 (ec83087_6711_1g1_151 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_178 (ec83087_6711_1g1_700 p) ec83087_6711_1g1_624 ec83087_6711_1g1_133 (ec83087_6711_1g1_151 p) ec83087_6711_1g1_199 ec83087_6711_1g1_284 (ec83087_6711_1g1_734 p ec83087_6711_1g1_76 ec83087_6711_1g1_140 (nat_lit 5865) (ec83087_6711_1g1_730 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_6711_1g1_947 p))) (ec83087_6711_1g1_736 p (ec83087_6711_1g1_100 p) ec83087_6711_1g1_258 (nat_lit 256) (ec83087_6711_1g1_731 p ec83087_6711_1g1_53 (ec83087_6711_1g1_100 p) ec83087_6711_1g1_622 (ec83087_6711_1g1_728 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_6711_1g1_1212 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_420 p) ec83087_6711_1g1_707 → @Eq Real (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_367 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_723 ec83087_6711_1g1_707) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1063 p (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_420 p) ec83087_6711_1g1_723 ec83087_6711_1g1_707 (ec83087_6711_1g1_1210 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_668 ec83087_6711_1g1_592) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1029 p ec83087_6711_1g1_668 ec83087_6711_1g1_592 Bool.false Bool.false (ec83087_6711_1g1_1031 p (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_514 p) ec83087_6711_1g1_437 ec83087_6711_1g1_471 (ec83087_6711_1g1_1027 p ec83087_6711_1g1_223 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_1003 p) (ec83087_6711_1g1_1079 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_1020 p) (ec83087_6711_1g1_504 p) ec83087_6711_1g1_455 (nat_lit 2) (ec83087_6711_1g1_1023 p ec83087_6711_1g1_266 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_1010 p) (ec83087_6711_1g1_1026 p))) (ec83087_6711_1g1_851 p)) (ec83087_6711_1g1_1144 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_678 p) (Nat.add ec83087_6711_1g1_197 ec83087_6711_1g1_279) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6711_1g1_678 p) ec83087_6711_1g1_133 (ec83087_6711_1g1_151 p) ec83087_6711_1g1_197 ec83087_6711_1g1_279 (ec83087_6711_1g1_684 p ec83087_6711_1g1_76 ec83087_6711_1g1_144 (nat_lit 5865) (ec83087_6711_1g1_677 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_6711_1g1_920 p))) (ec83087_6711_1g1_685 p (ec83087_6711_1g1_100 p) ec83087_6711_1g1_246 (nat_lit 256) (ec83087_6711_1g1_683 p ec83087_6711_1g1_63 (ec83087_6711_1g1_100 p) (ec83087_6711_1g1_540 p) (ec83087_6711_1g1_679 p))) (ec83087_6711_1g1_1218 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_887 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_882 ec83087_6711_1g1_887) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_882 ec83087_6711_1g1_887 Bool.false Bool.true (ec83087_6711_1g1_1217 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_678 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_6711_1g1_432) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_686 p ec83087_6711_1g1_432 Bool.true (nat_lit 299) (ec83087_6711_1g1_1221 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_388 ec83087_6711_1g1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_491 ec83087_6711_1g1_470) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_995 p ec83087_6711_1g1_388 ec83087_6711_1g1_125 ec83087_6711_1g1_491 ec83087_6711_1g1_470 (ec83087_6711_1g1_992 p ec83087_6711_1g1_348 ec83087_6711_1g1_472 (nat_lit 100) (ec83087_6711_1g1_988 p ec83087_6711_1g1_27 ec83087_6711_1g1_348 ec83087_6711_1g1_215 (ec83087_6711_1g1_1118 p))) (ec83087_6711_1g1_999 p (nat_lit 70) (ec83087_6711_1g1_1120 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_491 ec83087_6711_1g1_470) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1224 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_678 p) ec83087_6711_1g1_462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_678 p) (Nat.add ec83087_6711_1g1_464 ec83087_6711_1g1_462) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6711_1g1_678 p) ec83087_6711_1g1_464 ec83087_6711_1g1_462 Bool.true Bool.false (ec83087_6711_1g1_1223 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_459 (ec83087_6711_1g1_1038 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_459 (ec83087_6711_1g1_877 p) (ec83087_6711_1g1_1038 p) (ec83087_6711_1g1_1208 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_877 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_459) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_459 (ec83087_6711_1g1_877 p) (ec83087_6711_1g1_1038 p) (ec83087_6711_1g1_1208 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_459) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_459 (ec83087_6711_1g1_877 p) (ec83087_6711_1g1_1038 p) (ec83087_6711_1g1_1208 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_408 p)) (ec83087_6711_1g1_445 ec83087_6711_1g1_263) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (Nat.add (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) (Nat.mul (Nat.succ n) (Nat.add (ec83087_6711_1g1_445 ec83087_6711_1g1_263) (Nat.add ec83087_6711_1g1_493 ec83087_6711_1g1_490))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) Bool.true → @LT.lt Real Real.instLT (ec83087_6711_1g1_585 p) (ec83087_6711_1g1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p) (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) (ec83087_6711_1g1_585 p) (ec83087_6711_1g1_408 p) (Nat.add ec83087_6711_1g1_493 ec83087_6711_1g1_490) (ec83087_6711_1g1_445 ec83087_6711_1g1_263) (ec83087_6711_1g1_1214 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 511999)) ec83087_6711_1g1_862) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_862 Bool.false (nat_lit 511999) (ec83087_6711_1g1_1216 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_826 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_689 ec83087_6711_1g1_826) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_689 ec83087_6711_1g1_826 Bool.true Bool.true (ec83087_6711_1g1_1225 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) ec83087_6711_1g1_694 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_801 ec83087_6711_1g1_694) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1029 p ec83087_6711_1g1_801 ec83087_6711_1g1_694 Bool.false Bool.true (ec83087_6711_1g1_1220 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_678 p) (Nat.add ec83087_6711_1g1_464 ec83087_6711_1g1_462) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1226 p (ec83087_6711_1g1_686 p ec83087_6711_1g1_434 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6711_1g1_678 p) (ec83087_6711_1g1_174 p) (ec83087_6711_1g1_405 p) ec83087_6711_1g1_280 ec83087_6711_1g1_226 (ec83087_6711_1g1_684 p (ec83087_6711_1g1_100 p) ec83087_6711_1g1_257 (nat_lit 300) (ec83087_6711_1g1_677 p ec83087_6711_1g1_63 (ec83087_6711_1g1_100 p) (ec83087_6711_1g1_540 p) (ec83087_6711_1g1_679 p))) (ec83087_6711_1g1_683 p ec83087_6711_1g1_9 (ec83087_6711_1g1_405 p) ec83087_6711_1g1_207 (ec83087_6711_1g1_874 p)) (ec83087_6711_1g1_302 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_427 p) (ec83087_6711_1g1_467 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_530 ec83087_6711_1g1_748) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_995 p (ec83087_6711_1g1_427 p) (ec83087_6711_1g1_467 p) ec83087_6711_1g1_530 ec83087_6711_1g1_748 (ec83087_6711_1g1_992 p (ec83087_6711_1g1_409 p) ec83087_6711_1g1_517 (nat_lit 65536) (ec83087_6711_1g1_988 p ec83087_6711_1g1_159 (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_785 p) (ec83087_6711_1g1_1110 p))) (ec83087_6711_1g1_1159 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_530 ec83087_6711_1g1_748) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1235 p (ec83087_6711_1g1_526 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_498 ec83087_6711_1g1_774) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1143 p (ec83087_6711_1g1_997 p ec83087_6711_1g1_764 Bool.false (nat_lit 655359999999) (ec83087_6711_1g1_991 p (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_420 p) ec83087_6711_1g1_582 ec83087_6711_1g1_571 (ec83087_6711_1g1_988 p ec83087_6711_1g1_336 (ec83087_6711_1g1_367 p) (ec83087_6711_1g1_915 p) (ec83087_6711_1g1_1088 p)) (ec83087_6711_1g1_987 p ec83087_6711_1g1_309 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_899 p) (ec83087_6711_1g1_1095 p)) (ec83087_6711_1g1_399 p)))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_366 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_745 ec83087_6711_1g1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1063 p (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_424 p) ec83087_6711_1g1_745 ec83087_6711_1g1_740 (ec83087_6711_1g1_1061 p ec83087_6711_1g1_528 (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_1051 p) (ec83087_6711_1g1_1098 p)) (ec83087_6711_1g1_1158 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_745 ec83087_6711_1g1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1238 p (ec83087_6711_1g1_402 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_132 (ec83087_6711_1g1_426 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_6711_1g1_101 (ec83087_6711_1g1_623 p) (Nat.add ec83087_6711_1g1_464 ec83087_6711_1g1_462) ec83087_6711_1g1_132 (ec83087_6711_1g1_426 p) (Nat.mul (nat_lit 439875) ec83087_6711_1g1_162) (Nat.mul (nat_lit 64) ec83087_6711_1g1_188) (ec83087_6711_1g1_685 p ec83087_6711_1g1_76 ec83087_6711_1g1_162 (nat_lit 439875) (ec83087_6711_1g1_683 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_6711_1g1_920 p))) (ec83087_6711_1g1_684 p (ec83087_6711_1g1_405 p) ec83087_6711_1g1_188 (nat_lit 64) (ec83087_6711_1g1_677 p ec83087_6711_1g1_9 (ec83087_6711_1g1_405 p) ec83087_6711_1g1_207 (ec83087_6711_1g1_874 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_6711_1g1_1234 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 999)) ec83087_6711_1g1_817) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_817 Bool.true (nat_lit 999) (ec83087_6711_1g1_1236 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_393 ec83087_6711_1g1_607 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_877 p) ec83087_6711_1g1_393) (Nat.add ec83087_6711_1g1_712 ec83087_6711_1g1_607) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1062 p (ec83087_6711_1g1_877 p) ec83087_6711_1g1_393 ec83087_6711_1g1_712 ec83087_6711_1g1_607 (ec83087_6711_1g1_1229 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_869 p)) ec83087_6711_1g1_853 → @Eq Real (ec83087_6711_1g1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_869 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_711 ec83087_6711_1g1_853) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1064 p (ec83087_6711_1g1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_869 p)) ec83087_6711_1g1_711 ec83087_6711_1g1_853 (ec83087_6711_1g1_1228 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_885 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_866 ec83087_6711_1g1_885) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_866 ec83087_6711_1g1_885 Bool.false Bool.true (ec83087_6711_1g1_1231 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_420 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_435) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_435 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_1018 p) (ec83087_6711_1g1_1227 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_435 (ec83087_6711_1g1_1018 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_435 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_1018 p) (ec83087_6711_1g1_1227 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_420 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_435) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_435 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_1018 p) (ec83087_6711_1g1_1227 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_744 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_822 ec83087_6711_1g1_744) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_822 ec83087_6711_1g1_744 Bool.true Bool.true (ec83087_6711_1g1_1241 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.add ec83087_6711_1g1_243 ec83087_6711_1g1_321) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_781 p ec83087_6711_1g1_132 (ec83087_6711_1g1_426 p) ec83087_6711_1g1_243 ec83087_6711_1g1_321 (ec83087_6711_1g1_782 p ec83087_6711_1g1_76 ec83087_6711_1g1_208 (nat_lit 439875) (ec83087_6711_1g1_775 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_6711_1g1_1002 p))) (ec83087_6711_1g1_780 p (ec83087_6711_1g1_405 p) ec83087_6711_1g1_303 (nat_lit 64) (ec83087_6711_1g1_778 p ec83087_6711_1g1_102 (ec83087_6711_1g1_405 p) ec83087_6711_1g1_602 (ec83087_6711_1g1_771 p))) (ec83087_6711_1g1_1240 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_6711_1g1_487) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_779 p ec83087_6711_1g1_487 Bool.true (nat_lit 9) (ec83087_6711_1g1_1249 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 511999)) ec83087_6711_1g1_860) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_860 Bool.false (nat_lit 511999) (ec83087_6711_1g1_1239 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) ec83087_6711_1g1_299 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.add ec83087_6711_1g1_511 ec83087_6711_1g1_299) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_784 p ec83087_6711_1g1_511 ec83087_6711_1g1_299 Bool.true Bool.true (ec83087_6711_1g1_1250 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_108 p) ec83087_6711_1g1_692 → @LE.le Real Real.instLE (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_108 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_708 ec83087_6711_1g1_692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1066 p (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_108 p) ec83087_6711_1g1_708 ec83087_6711_1g1_692 (ec83087_6711_1g1_1247 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.add ec83087_6711_1g1_511 ec83087_6711_1g1_299) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1252 p (ec83087_6711_1g1_779 p ec83087_6711_1g1_251 Bool.true (nat_lit 4370077) (ec83087_6711_1g1_781 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_76 (nat_lit 0) ec83087_6711_1g1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_773 p)) (ec83087_6711_1g1_1012 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_354 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_412 (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_1011 p) (ec83087_6711_1g1_1246 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_354 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_412) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_412 (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_1011 p) (ec83087_6711_1g1_1246 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_412 (ec83087_6711_1g1_1011 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_412 (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_1011 p) (ec83087_6711_1g1_1246 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_820 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_863 ec83087_6711_1g1_820) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_863 ec83087_6711_1g1_820 Bool.false Bool.false (ec83087_6711_1g1_1251 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_354 p))) ec83087_6711_1g1_706 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1067 p (ec83087_6711_1g1_354 p) ec83087_6711_1g1_706 (ec83087_6711_1g1_1255 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_71 p) ec83087_6711_1g1_758 → @Eq Real (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_704 ec83087_6711_1g1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1064 p (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_71 p) ec83087_6711_1g1_704 ec83087_6711_1g1_758 (ec83087_6711_1g1_1256 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (Nat.add (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) (Nat.mul (Nat.succ n) (Nat.add (ec83087_6711_1g1_445 ec83087_6711_1g1_263) (Nat.add ec83087_6711_1g1_493 ec83087_6711_1g1_490))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) Bool.true → @LT.lt Real Real.instLT (ec83087_6711_1g1_585 p) (ec83087_6711_1g1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1230 p (ec83087_6711_1g1_988 p ec83087_6711_1g1_263 (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_846 p) (ec83087_6711_1g1_1103 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (Nat.add (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec83087_6711_1g1_445 ec83087_6711_1g1_263) (Nat.add ec83087_6711_1g1_493 ec83087_6711_1g1_490))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) Bool.true → @LT.lt Real Real.instLT (ec83087_6711_1g1_585 p) (ec83087_6711_1g1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1261 p (nat_lit 49)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166996111622167200) ec83087_6711_1g1_441 (ec83087_6711_1g1_982 p)) (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) Bool.true → @LT.lt Real Real.instLT (ec83087_6711_1g1_585 p) (ec83087_6711_1g1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1262 p ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_374 (ec83087_6711_1g1_1006 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_374 (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_1006 p) (ec83087_6711_1g1_1257 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_408 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_374 (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_1006 p) (ec83087_6711_1g1_1257 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_408 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_374 (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_1006 p) (ec83087_6711_1g1_1257 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_869 p)) (Nat.add ec83087_6711_1g1_727 ec83087_6711_1g1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1203 p (ec83087_6711_1g1_1121 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_408 p) ec83087_6711_1g1_699 → @Eq Real (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_370 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_706 ec83087_6711_1g1_699) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1063 p (ec83087_6711_1g1_370 p) (ec83087_6711_1g1_408 p) ec83087_6711_1g1_706 ec83087_6711_1g1_699 (ec83087_6711_1g1_1259 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_951 p) (Nat.add ec83087_6711_1g1_186 ec83087_6711_1g1_601) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1196 p (ec83087_6711_1g1_1148 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_773 p) (Nat.add ec83087_6711_1g1_613 ec83087_6711_1g1_611) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_784 p ec83087_6711_1g1_613 ec83087_6711_1g1_611 Bool.true Bool.true (ec83087_6711_1g1_784 p ec83087_6711_1g1_319 ec83087_6711_1g1_496 Bool.false Bool.true (ec83087_6711_1g1_779 p ec83087_6711_1g1_288 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6711_1g1_773 p) ec83087_6711_1g1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_247 (nat_lit 0) (ec83087_6711_1g1_775 p ec83087_6711_1g1_33 ec83087_6711_1g1_131 ec83087_6711_1g1_196 (ec83087_6711_1g1_968 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6711_1g1_773 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_6711_1g1_131 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec83087_6711_1g1_779 p ec83087_6711_1g1_466 Bool.true (nat_lit 4095) (ec83087_6711_1g1_781 p ec83087_6711_1g1_383 ec83087_6711_1g1_117 ec83087_6711_1g1_306 ec83087_6711_1g1_255 (ec83087_6711_1g1_782 p ec83087_6711_1g1_348 ec83087_6711_1g1_291 (nat_lit 10) (ec83087_6711_1g1_775 p ec83087_6711_1g1_46 ec83087_6711_1g1_348 ec83087_6711_1g1_403 (ec83087_6711_1g1_917 p))) (ec83087_6711_1g1_780 p ec83087_6711_1g1_76 ec83087_6711_1g1_225 (nat_lit 7) (ec83087_6711_1g1_1012 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_6711_1g1_60 ec83087_6711_1g1_520 (Nat.add ec83087_6711_1g1_194 ec83087_6711_1g1_166) ec83087_6711_1g1_383 ec83087_6711_1g1_117 (Nat.mul (nat_lit 10) ec83087_6711_1g1_177) (Nat.mul (nat_lit 7) ec83087_6711_1g1_111) (ec83087_6711_1g1_566 ec83087_6711_1g1_348 ec83087_6711_1g1_177 (nat_lit 10) (ec83087_6711_1g1_559 ec83087_6711_1g1_32 ec83087_6711_1g1_348 ec83087_6711_1g1_209 ec83087_6711_1g1_564)) (ec83087_6711_1g1_570 ec83087_6711_1g1_76 ec83087_6711_1g1_111 (nat_lit 7) (ec83087_6711_1g1_565 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_6711_1g1_819)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6711_1g1_562 ec83087_6711_1g1_388 ec83087_6711_1g1_125 ec83087_6711_1g1_194 ec83087_6711_1g1_166 (ec83087_6711_1g1_570 ec83087_6711_1g1_348 ec83087_6711_1g1_138 (nat_lit 100) (ec83087_6711_1g1_565 ec83087_6711_1g1_32 ec83087_6711_1g1_348 ec83087_6711_1g1_209 ec83087_6711_1g1_564)) (ec83087_6711_1g1_566 ec83087_6711_1g1_76 ec83087_6711_1g1_113 (nat_lit 70) (ec83087_6711_1g1_559 (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_6711_1g1_819)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec83087_6711_1g1_1254 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_512 p) ec83087_6711_1g1_573 → @Eq Real (ec83087_6711_1g1_512 p) (ec83087_6711_1g1_408 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_697 ec83087_6711_1g1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1063 p (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_512 p) ec83087_6711_1g1_697 ec83087_6711_1g1_573 (ec83087_6711_1g1_1266 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_358 (ec83087_6711_1g1_1005 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_358 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_1005 p) (ec83087_6711_1g1_1264 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_108 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_358 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_1005 p) (ec83087_6711_1g1_1264 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_358) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_358 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_1005 p) (ec83087_6711_1g1_1264 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_709 ec83087_6711_1g1_766) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1213 p (ec83087_6711_1g1_1136 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_743 ec83087_6711_1g1_760) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1195 p (ec83087_6711_1g1_1162 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_483 (ec83087_6711_1g1_405 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_6711_1g1_141 (ec83087_6711_1g1_752 p) (Nat.add ec83087_6711_1g1_613 ec83087_6711_1g1_611) ec83087_6711_1g1_483 (ec83087_6711_1g1_405 p) (Nat.add ec83087_6711_1g1_250 ec83087_6711_1g1_313) (ec83087_6711_1g1_182 ec83087_6711_1g1_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6711_1g1_773 p) ec83087_6711_1g1_131 ec83087_6711_1g1_386 ec83087_6711_1g1_250 ec83087_6711_1g1_313 (ec83087_6711_1g1_778 p ec83087_6711_1g1_33 ec83087_6711_1g1_131 ec83087_6711_1g1_196 (ec83087_6711_1g1_968 p)) (ec83087_6711_1g1_780 p ec83087_6711_1g1_348 ec83087_6711_1g1_273 (nat_lit 64) (ec83087_6711_1g1_778 p ec83087_6711_1g1_46 ec83087_6711_1g1_348 ec83087_6711_1g1_403 (ec83087_6711_1g1_917 p)))) (ec83087_6711_1g1_775 p ec83087_6711_1g1_102 (ec83087_6711_1g1_405 p) ec83087_6711_1g1_602 (ec83087_6711_1g1_771 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_6711_1g1_1270 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_6711_1g1_108 p))) (Nat.mul (nat_lit 10000) ec83087_6711_1g1_688) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1065 p (ec83087_6711_1g1_108 p) ec83087_6711_1g1_688 (nat_lit 10000) (ec83087_6711_1g1_1274 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_332 (ec83087_6711_1g1_1001 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_332 (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_1001 p) (ec83087_6711_1g1_1272 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_409 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_332) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_332 (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_1001 p) (ec83087_6711_1g1_1272 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_409 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_332) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_332 (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_1001 p) (ec83087_6711_1g1_1272 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_868 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_170 (ec83087_6711_1g1_946 p) (Nat.add ec83087_6711_1g1_186 ec83087_6711_1g1_601) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_868 p) (nat_lit 0) ec83087_6711_1g1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6711_1g1_951 p)) (ec83087_6711_1g1_952 p ec83087_6711_1g1_20 (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_799 p) (ec83087_6711_1g1_1046 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_6711_1g1_1269 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_6711_1g1_868 p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 5)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_6711_1g1_365 p))) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_868 p)) ec83087_6711_1g1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_365 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.ratioLe_q842 Bool.false Bool.false Bool.false (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_365 p) (nat_lit 1) (nat_lit 5) ec83087_6711_1g1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.chargeInv_q842 Bool.false (nat_lit 5) (nat_lit 1) ((by decide +kernel))) (ec83087_6711_1g1_1282 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_558 ec83087_6711_1g1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1178 p (ec83087_6711_1g1_1205 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_409 p) ec83087_6711_1g1_682 → @Eq Real (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_137 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_695 ec83087_6711_1g1_682) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1063 p (ec83087_6711_1g1_137 p) (ec83087_6711_1g1_409 p) ec83087_6711_1g1_695 ec83087_6711_1g1_682 (ec83087_6711_1g1_1278 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_6711_1g1_367 p) ec83087_6711_1g1_124 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_6711_1g1_367 p) ec83087_6711_1g1_124) (ec83087_6711_1g1_405 p) ec83087_6711_1g1_483 (ec83087_6711_1g1_52 (nat_lit 64) (ec83087_6711_1g1_367 p) ec83087_6711_1g1_76 ((ec83087_6711_1g1_293 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_509 (ec83087_6711_1g1_64 p) ec83087_6711_1g1_1074 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1))) (ec83087_6711_1g1_1277 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_6711_1g1_367 p) ec83087_6711_1g1_124 (ec83087_6711_1g1_1286 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_974 p) (Nat.add ec83087_6711_1g1_786 ec83087_6711_1g1_777) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1202 p (ec83087_6711_1g1_1184 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_71 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_704 ec83087_6711_1g1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1260 p (ec83087_6711_1g1_1069 p (ec83087_6711_1g1_37 p) ec83087_6711_1g1_753 (nat_lit 50) (ec83087_6711_1g1_1099 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_704 ec83087_6711_1g1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1289 p (ec83087_6711_1g1_270 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_6711_1g1_409 p))) (Nat.mul (nat_lit 65536) ec83087_6711_1g1_680) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1065 p (ec83087_6711_1g1_409 p) ec83087_6711_1g1_680 (nat_lit 65536) (ec83087_6711_1g1_1281 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_556 ec83087_6711_1g1_735) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1179 p (ec83087_6711_1g1_1211 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_372 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_304) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_304 (ec83087_6711_1g1_372 p) (ec83087_6711_1g1_983 p) (ec83087_6711_1g1_1279 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_304 (ec83087_6711_1g1_983 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_304 (ec83087_6711_1g1_372 p) (ec83087_6711_1g1_983 p) (ec83087_6711_1g1_1279 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_372 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_304) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_304 (ec83087_6711_1g1_372 p) (ec83087_6711_1g1_983 p) (ec83087_6711_1g1_1279 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_850) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_850 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1290 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_467 p) ec83087_6711_1g1_825 → @LT.lt Real Real.instLT (ec83087_6711_1g1_427 p) (ec83087_6711_1g1_467 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_690 ec83087_6711_1g1_825) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1068 p (ec83087_6711_1g1_427 p) (ec83087_6711_1g1_467 p) ec83087_6711_1g1_690 ec83087_6711_1g1_825 (ec83087_6711_1g1_1291 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_283 (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_970 p) (ec83087_6711_1g1_1294 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_283 (ec83087_6711_1g1_970 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_283 (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_970 p) (ec83087_6711_1g1_1294 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_418 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_283 (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_970 p) (ec83087_6711_1g1_1294 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_856 ec83087_6711_1g1_809) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_856 ec83087_6711_1g1_809 Bool.false Bool.false (ec83087_6711_1g1_1296 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_372 p) ec83087_6711_1g1_675 → @Eq Real (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_372 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_666 ec83087_6711_1g1_675) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1064 p (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_372 p) ec83087_6711_1g1_666 ec83087_6711_1g1_675 (ec83087_6711_1g1_1300 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_359 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_260) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_260 (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_963 p) (ec83087_6711_1g1_1299 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_260 (ec83087_6711_1g1_963 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_260 (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_963 p) (ec83087_6711_1g1_1299 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_359 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_260) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_260 (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_963 p) (ec83087_6711_1g1_1299 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_794 ec83087_6711_1g1_870) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_794 ec83087_6711_1g1_870 Bool.false Bool.false (ec83087_6711_1g1_997 p ec83087_6711_1g1_790 Bool.false (nat_lit 999) (ec83087_6711_1g1_991 p (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_424 p) ec83087_6711_1g1_595 ec83087_6711_1g1_588 (ec83087_6711_1g1_988 p ec83087_6711_1g1_377 (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_957 p) (ec83087_6711_1g1_1055 p)) (ec83087_6711_1g1_987 p ec83087_6711_1g1_355 (ec83087_6711_1g1_424 p) (ec83087_6711_1g1_939 p) (ec83087_6711_1g1_1084 p)) (ec83087_6711_1g1_402 p))) (ec83087_6711_1g1_1276 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_792 ec83087_6711_1g1_865) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_792 ec83087_6711_1g1_865 Bool.false Bool.false (ec83087_6711_1g1_997 p ec83087_6711_1g1_787 Bool.false (nat_lit 49) (ec83087_6711_1g1_993 p (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_71 p) ec83087_6711_1g1_553 ec83087_6711_1g1_631 (ec83087_6711_1g1_988 p ec83087_6711_1g1_289 (ec83087_6711_1g1_354 p) (ec83087_6711_1g1_879 p) (ec83087_6711_1g1_1102 p)) (ec83087_6711_1g1_989 p (ec83087_6711_1g1_37 p) ec83087_6711_1g1_610 (nat_lit 50) (ec83087_6711_1g1_1054 p)) (ec83087_6711_1g1_270 p))) (ec83087_6711_1g1_1275 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_397 ec83087_6711_1g1_489) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_929 p ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) ec83087_6711_1g1_397 ec83087_6711_1g1_489 (ec83087_6711_1g1_938 p (nat_lit 18446744073709551616) (ec83087_6711_1g1_1096 p)) (ec83087_6711_1g1_1077 p) (ec83087_6711_1g1_1287 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_203 (ec83087_6711_1g1_961 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_203 ec83087_6711_1g1_38 (ec83087_6711_1g1_961 p) (ec83087_6711_1g1_1304 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) ec83087_6711_1g1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_203 ec83087_6711_1g1_38 (ec83087_6711_1g1_961 p) (ec83087_6711_1g1_1304 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_203) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_203 ec83087_6711_1g1_38 (ec83087_6711_1g1_961 p) (ec83087_6711_1g1_1304 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.mul (Nat.succ (nat_lit 98303999998)) ec83087_6711_1g1_657) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_926 p ec83087_6711_1g1_657 Bool.true (nat_lit 98303999998) (ec83087_6711_1g1_1308 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_964 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_914 ec83087_6711_1g1_964) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_914 ec83087_6711_1g1_964 Bool.false Bool.true (ec83087_6711_1g1_1307 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_38)) ec83087_6711_1g1_632 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1067 p ec83087_6711_1g1_38 ec83087_6711_1g1_632 (ec83087_6711_1g1_1310 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_6711_1g1_38)) (Nat.mul (nat_lit 256) ec83087_6711_1g1_633) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1065 p ec83087_6711_1g1_38 ec83087_6711_1g1_633 (nat_lit 256) (ec83087_6711_1g1_1311 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec83087_6711_1g1_868 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec83087_6711_1g1_365 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 56) ec83087_6711_1g1_220 (ec83087_6711_1g1_969 p) (Nat.add ec83087_6711_1g1_786 ec83087_6711_1g1_777) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (ec83087_6711_1g1_868 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec83087_6711_1g1_365 p)) (Nat.mul (nat_lit 1) ec83087_6711_1g1_311) (Nat.mul (nat_lit 5) ec83087_6711_1g1_290) (ec83087_6711_1g1_979 p (ec83087_6711_1g1_868 p) ec83087_6711_1g1_311 (nat_lit 1) (ec83087_6711_1g1_971 p ec83087_6711_1g1_45 (ec83087_6711_1g1_868 p) (ec83087_6711_1g1_829 p) (ec83087_6711_1g1_1081 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6711_1g1_974 p) (ec83087_6711_1g1_365 p) ec83087_6711_1g1_290 (nat_lit 5) (ec83087_6711_1g1_972 p ec83087_6711_1g1_15 (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_797 p) (ec83087_6711_1g1_1086 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec83087_6711_1g1_1288 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_406 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_154 (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_944 p) (ec83087_6711_1g1_1309 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_406 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_154 (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_944 p) (ec83087_6711_1g1_1309 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_154 (ec83087_6711_1g1_944 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_154 (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_944 p) (ec83087_6711_1g1_1309 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec83087_6711_1g1_348) ec83087_6711_1g1_605 → @LE.le Real Real.instLE ec83087_6711_1g1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec83087_6711_1g1_348) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_651 ec83087_6711_1g1_605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1066 p ec83087_6711_1g1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec83087_6711_1g1_348) ec83087_6711_1g1_651 ec83087_6711_1g1_605 (ec83087_6711_1g1_1315 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_367 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_723 ec83087_6711_1g1_707) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1219 p (ec83087_6711_1g1_1245 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_723 ec83087_6711_1g1_707) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1321 p (ec83087_6711_1g1_399 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_689 ec83087_6711_1g1_826) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1232 p (ec83087_6711_1g1_1237 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_369 p) ec83087_6711_1g1_655 → @Eq Real (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_369 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_609 ec83087_6711_1g1_655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1064 p (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_369 p) ec83087_6711_1g1_609 ec83087_6711_1g1_655 (ec83087_6711_1g1_1318 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_105 ec83087_6711_1g1_348 (ec83087_6711_1g1_937 p) (ec83087_6711_1g1_1319 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) ec83087_6711_1g1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_105 ec83087_6711_1g1_348 (ec83087_6711_1g1_937 p) (ec83087_6711_1g1_1319 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_105 (ec83087_6711_1g1_937 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_105 ec83087_6711_1g1_348 (ec83087_6711_1g1_937 p) (ec83087_6711_1g1_1319 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_884 ec83087_6711_1g1_918) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_884 ec83087_6711_1g1_918 Bool.true Bool.false (ec83087_6711_1g1_1323 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 201326591999999)) ec83087_6711_1g1_839) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_839 Bool.false (nat_lit 201326591999999) (ec83087_6711_1g1_1322 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6711_1g1_348)) (Nat.mul (nat_lit 100) ec83087_6711_1g1_597) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1065 p ec83087_6711_1g1_348 ec83087_6711_1g1_597 (nat_lit 100) (ec83087_6711_1g1_1325 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec83087_6711_1g1_348) (Nat.mul (nat_lit 595) ec83087_6711_1g1_600) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1073 p (nat_lit 595) (ec83087_6711_1g1_1326 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_6711_1g1_348) (Nat.mul (nat_lit 1) ec83087_6711_1g1_600) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1073 p (nat_lit 1) (ec83087_6711_1g1_1326 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_907 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_54 (ec83087_6711_1g1_907 p) (ec83087_6711_1g1_614 p) (ec83087_6711_1g1_1327 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_54 (ec83087_6711_1g1_614 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_54 (ec83087_6711_1g1_907 p) (ec83087_6711_1g1_614 p) (ec83087_6711_1g1_1327 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_907 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_54 (ec83087_6711_1g1_907 p) (ec83087_6711_1g1_614 p) (ec83087_6711_1g1_1327 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_359 p) (ec83087_6711_1g1_81 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_757 ec83087_6711_1g1_643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1063 p (ec83087_6711_1g1_81 p) (ec83087_6711_1g1_359 p) ec83087_6711_1g1_757 ec83087_6711_1g1_643 (ec83087_6711_1g1_1065 p (ec83087_6711_1g1_37 p) ec83087_6711_1g1_754 (nat_lit 70) (ec83087_6711_1g1_1061 p ec83087_6711_1g1_542 (ec83087_6711_1g1_37 p) (ec83087_6711_1g1_1053 p) (ec83087_6711_1g1_1060 p))) (ec83087_6711_1g1_1305 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_757 ec83087_6711_1g1_643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1336 p (ec83087_6711_1g1_269 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_933 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_842 ec83087_6711_1g1_933) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_842 ec83087_6711_1g1_933 Bool.false Bool.false (ec83087_6711_1g1_1329 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_125 ec83087_6711_1g1_577 → @LT.lt Real Real.instLT ec83087_6711_1g1_388 ec83087_6711_1g1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_616 ec83087_6711_1g1_577) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1068 p ec83087_6711_1g1_388 ec83087_6711_1g1_125 ec83087_6711_1g1_616 ec83087_6711_1g1_577 (ec83087_6711_1g1_1330 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (ec83087_6711_1g1_512 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 ec83087_6711_1g1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p ec83087_6711_1g1_28 (ec83087_6711_1g1_512 p) ec83087_6711_1g1_201 (ec83087_6711_1g1_1334 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p) ec83087_6711_1g1_28 ec83087_6711_1g1_201 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1058 p ec83087_6711_1g1_28 (ec83087_6711_1g1_512 p) ec83087_6711_1g1_201 (ec83087_6711_1g1_1334 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6711_1g1_512 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 ec83087_6711_1g1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p ec83087_6711_1g1_28 (ec83087_6711_1g1_512 p) ec83087_6711_1g1_201 (ec83087_6711_1g1_1334 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_838) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_838 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1337 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_877 p) ec83087_6711_1g1_393) ec83087_6711_1g1_823 → @LE.le Real Real.instLE (ec83087_6711_1g1_907 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_877 p) ec83087_6711_1g1_393) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_589 ec83087_6711_1g1_823) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1066 p (ec83087_6711_1g1_907 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_877 p) ec83087_6711_1g1_393) ec83087_6711_1g1_589 ec83087_6711_1g1_823 (ec83087_6711_1g1_1333 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_479 ec83087_6711_1g1_579) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1177 p (ec83087_6711_1g1_1287 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (Nat.add (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) (Nat.mul (Nat.succ n) (Nat.add (ec83087_6711_1g1_560 ec83087_6711_1g1_304) (Nat.mul (nat_lit 8) ec83087_6711_1g1_746))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_6711_1g1_366 p)) (ec83087_6711_1g1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1165 p (ec83087_6711_1g1_1293 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (Nat.add (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) (Nat.mul (Nat.succ (nat_lit 25599)) (Nat.add (ec83087_6711_1g1_560 ec83087_6711_1g1_304) (Nat.mul (nat_lit 8) ec83087_6711_1g1_746))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_6711_1g1_366 p)) (ec83087_6711_1g1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1346 p (nat_lit 25599)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_6711_1g1_366 p)) (ec83087_6711_1g1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1347 p ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) Bool.true → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_6711_1g1_366 p)) (ec83087_6711_1g1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1348 p Bool.true

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.mul (Nat.succ (nat_lit 655359999999)) ec83087_6711_1g1_737) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_997 p ec83087_6711_1g1_737 Bool.true (nat_lit 655359999999) (ec83087_6711_1g1_1345 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6711_1g1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6711_1g1_557 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1061 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14855280471424563301205490335470000)) (ec83087_6711_1g1_1341 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14855280471424563301205490335470000) ec83087_6711_1g1_557 (ec83087_6711_1g1_1056 p)) ec83087_6711_1g1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6711_1g1_557 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1059 p (nat_lit 1) ec83087_6711_1g1_76 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14855280471424563301205490335470000)) (ec83087_6711_1g1_1341 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_907 p) ec83087_6711_1g1_587 → @LT.lt Real Real.instLT (ec83087_6711_1g1_512 p) (ec83087_6711_1g1_907 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_575 ec83087_6711_1g1_587) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1068 p (ec83087_6711_1g1_512 p) (ec83087_6711_1g1_907 p) ec83087_6711_1g1_575 ec83087_6711_1g1_587 (ec83087_6711_1g1_1342 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_810 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_841 ec83087_6711_1g1_810) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_841 ec83087_6711_1g1_810 Bool.false Bool.false (ec83087_6711_1g1_1343 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_770 ec83087_6711_1g1_673) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_928 p ec83087_6711_1g1_770 ec83087_6711_1g1_673 Bool.true Bool.true (ec83087_6711_1g1_929 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_6711_1g1_405 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_367 p) ec83087_6711_1g1_118) ec83087_6711_1g1_522 ec83087_6711_1g1_647 (ec83087_6711_1g1_927 p (ec83087_6711_1g1_405 p) ec83087_6711_1g1_499 (nat_lit 65536) (ec83087_6711_1g1_921 p ec83087_6711_1g1_285 (ec83087_6711_1g1_405 p) (ec83087_6711_1g1_880 p) (ec83087_6711_1g1_1040 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6711_1g1_923 p) (ec83087_6711_1g1_367 p) ec83087_6711_1g1_118 ec83087_6711_1g1_489 ec83087_6711_1g1_391 (ec83087_6711_1g1_1077 p) (ec83087_6711_1g1_931 p ec83087_6711_1g1_76 ec83087_6711_1g1_351 (nat_lit 1048576) (ec83087_6711_1g1_1097 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_6711_1g1_367 p)).2.1 (ec83087_6711_1g1_78 p ec83087_6711_1g1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)) (ec83087_6711_1g1_1312 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_6711_1g1_76)) (Nat.mul (nat_lit 18446744073709551616) ec83087_6711_1g1_567) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1065 p ec83087_6711_1g1_76 ec83087_6711_1g1_567 (nat_lit 18446744073709551616) (ec83087_6711_1g1_1351 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_6711_1g1_76) (Nat.mul (nat_lit 70) ec83087_6711_1g1_569) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1072 p (nat_lit 70) (ec83087_6711_1g1_1352 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_6711_1g1_76) (Nat.mul (nat_lit 1048576) ec83087_6711_1g1_569) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1072 p (nat_lit 1048576) (ec83087_6711_1g1_1352 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_869 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_711 ec83087_6711_1g1_853) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1243 p (ec83087_6711_1g1_1267 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add (nat_lit 0) ec83087_6711_1g1_569) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1068 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_76 (nat_lit 0) ec83087_6711_1g1_569 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_1057 p)) (ec83087_6711_1g1_1352 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add (nat_lit 0) ec83087_6711_1g1_569) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1360 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_367 p) ec83087_6711_1g1_725 → @LT.lt Real Real.instLT ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_580 ec83087_6711_1g1_725) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1068 p ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) ec83087_6711_1g1_580 ec83087_6711_1g1_725 (ec83087_6711_1g1_1356 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 3713820117856140824697050549393229)) ec83087_6711_1g1_576) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_576 Bool.true (nat_lit 3713820117856140824697050549393229) (ec83087_6711_1g1_1361 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6711_1g1_121 p) (ec83087_6711_1g1_418 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_732 ec83087_6711_1g1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1201 p (ec83087_6711_1g1_1298 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_732 ec83087_6711_1g1_667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6711_1g1_1364 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec83087_6711_1g1_79 p) (ec83087_6711_1g1_392 p) hlen (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec83087_6711_1g1_5 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_372 p) (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_78 p ec83087_6711_1g1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_372 p) (ec83087_6711_1g1_401 p))))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_869 p) ec83087_6711_1g1_67)) (Nat.add ec83087_6711_1g1_742 ec83087_6711_1g1_632) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1146 p (ec83087_6711_1g1_1314 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_108 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_708 ec83087_6711_1g1_692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1253 p (ec83087_6711_1g1_1273 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_708 ec83087_6711_1g1_692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1367 p (ec83087_6711_1g1_642 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_832) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_832 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1365 p hlen)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (ec83087_6711_1g1_406 p) ec83087_6711_1g1_618 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_869 p) ec83087_6711_1g1_67) (ec83087_6711_1g1_406 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_834 ec83087_6711_1g1_618) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1066 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_869 p) ec83087_6711_1g1_67) (ec83087_6711_1g1_406 p) ec83087_6711_1g1_834 ec83087_6711_1g1_618 (ec83087_6711_1g1_1366 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 201326591999999)) ec83087_6711_1g1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_831 Bool.false (nat_lit 201326591999999) (ec83087_6711_1g1_1368 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_370 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_706 ec83087_6711_1g1_699) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1268 p (ec83087_6711_1g1_1265 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_706 ec83087_6711_1g1_699) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1372 p (ec83087_6711_1g1_363 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_672 ec83087_6711_1g1_848) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_928 p ec83087_6711_1g1_672 ec83087_6711_1g1_848 Bool.false Bool.true (ec83087_6711_1g1_926 p ec83087_6711_1g1_658 Bool.false (nat_lit 98303999999) (ec83087_6711_1g1_930 p (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_108 p) ec83087_6711_1g1_478 ec83087_6711_1g1_416 (ec83087_6711_1g1_921 p ec83087_6711_1g1_204 (ec83087_6711_1g1_420 p) (ec83087_6711_1g1_814 p) (ec83087_6711_1g1_1078 p)) (ec83087_6711_1g1_922 p ec83087_6711_1g1_69 (ec83087_6711_1g1_108 p) (ec83087_6711_1g1_541 p) (ec83087_6711_1g1_1087 p)) (ec83087_6711_1g1_642 p))) (ec83087_6711_1g1_1355 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_833) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_833 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1373 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_959 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_835 ec83087_6711_1g1_959) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_835 ec83087_6711_1g1_959 Bool.false Bool.true (ec83087_6711_1g1_1371 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_366 p) ec83087_6711_1g1_118) (Nat.add ec83087_6711_1g1_746 ec83087_6711_1g1_574) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1062 p (ec83087_6711_1g1_366 p) ec83087_6711_1g1_118 ec83087_6711_1g1_746 ec83087_6711_1g1_574 (ec83087_6711_1g1_1112 p) (ec83087_6711_1g1_1358 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_837 ec83087_6711_1g1_916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_837 ec83087_6711_1g1_916 Bool.false Bool.false (ec83087_6711_1g1_1375 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_409 p) (ec83087_6711_1g1_137 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_695 ec83087_6711_1g1_682) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1285 p (ec83087_6711_1g1_1280 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_695 ec83087_6711_1g1_682) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1379 p (ec83087_6711_1g1_301 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 20132659199)) ec83087_6711_1g1_827) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_827 Bool.false (nat_lit 20132659199) (ec83087_6711_1g1_1380 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6711_1g1_1057 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_877 p) ec83087_6711_1g1_393) (Nat.add ec83087_6711_1g1_712 ec83087_6711_1g1_607) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1242 p (ec83087_6711_1g1_1332 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_124 (ec83087_6711_1g1_367 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_580 ec83087_6711_1g1_725) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1362 p (ec83087_6711_1g1_1209 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_923 p) (Nat.add ec83087_6711_1g1_824 ec83087_6711_1g1_890) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1170 p (ec83087_6711_1g1_1374 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_418 p) (ec83087_6711_1g1_372 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_666 ec83087_6711_1g1_675) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1302 p (ec83087_6711_1g1_1295 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_666 ec83087_6711_1g1_675) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1385 p (ec83087_6711_1g1_401 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_822 ec83087_6711_1g1_744) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1248 p (ec83087_6711_1g1_1350 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_815) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_815 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1386 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_868 p)) ec83087_6711_1g1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6711_1g1_365 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1283 p (ec83087_6711_1g1_1316 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_512 p) (ec83087_6711_1g1_408 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_697 ec83087_6711_1g1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1271 p (ec83087_6711_1g1_1340 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_697 ec83087_6711_1g1_573) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1390 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_765 p))

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_811 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1391 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_830 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_812 ec83087_6711_1g1_830) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_812 ec83087_6711_1g1_830 Bool.false Bool.false (ec83087_6711_1g1_1392 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6711_1g1_406 p) (ec83087_6711_1g1_369 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_609 ec83087_6711_1g1_655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1324 p (ec83087_6711_1g1_1303 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_609 ec83087_6711_1g1_655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1394 p (ec83087_6711_1g1_364 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_884 ec83087_6711_1g1_918) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1328 p (ec83087_6711_1g1_1306 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_803) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_803 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1395 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) ec83087_6711_1g1_1017 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_994 p ec83087_6711_1g1_998 ec83087_6711_1g1_1017 Bool.true Bool.true (ec83087_6711_1g1_1396 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec83087_6711_1g1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec83087_6711_1g1_348) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_651 ec83087_6711_1g1_605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1320 p (ec83087_6711_1g1_1331 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_651 ec83087_6711_1g1_605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1399 p ec83087_6711_1g1_231.2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 99)) ec83087_6711_1g1_802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_802 Bool.false (nat_lit 99) (ec83087_6711_1g1_1400 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_882 ec83087_6711_1g1_887) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1222 p (ec83087_6711_1g1_1387 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_512 p) (ec83087_6711_1g1_907 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_575 ec83087_6711_1g1_587) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1353 p (ec83087_6711_1g1_1335 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_427 p) (ec83087_6711_1g1_467 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_690 ec83087_6711_1g1_825) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1297 p (ec83087_6711_1g1_1377 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_690 ec83087_6711_1g1_825) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1404 p (ec83087_6711_1g1_526 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 307199)) ec83087_6711_1g1_883) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_883 Bool.true (nat_lit 307199) (ec83087_6711_1g1_1405 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6711_1g1_388 ec83087_6711_1g1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_616 ec83087_6711_1g1_577) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1339 p (ec83087_6711_1g1_1357 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_616 ec83087_6711_1g1_577) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1407 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_869 p) ec83087_6711_1g1_67) (ec83087_6711_1g1_406 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_834 ec83087_6711_1g1_618) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1370 p (ec83087_6711_1g1_1317 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 850)) ec83087_6711_1g1_789) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_789 Bool.true (nat_lit 850) (ec83087_6711_1g1_1408 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_863 ec83087_6711_1g1_820) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1258 p (ec83087_6711_1g1_1388 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_594 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_795 ec83087_6711_1g1_594) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_795 ec83087_6711_1g1_594 Bool.true Bool.true (ec83087_6711_1g1_1410 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_580 ec83087_6711_1g1_725) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1383 p (ec83087_6711_1g1_1287 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 201326591999999)) ec83087_6711_1g1_818) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_818 Bool.true (nat_lit 201326591999999) (ec83087_6711_1g1_1413 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_836 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_821 ec83087_6711_1g1_836) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_821 ec83087_6711_1g1_836 Bool.true Bool.false (ec83087_6711_1g1_1414 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6711_1g1_907 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6711_1g1_877 p) ec83087_6711_1g1_393) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_589 ec83087_6711_1g1_823) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1344 p (ec83087_6711_1g1_1382 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_866 ec83087_6711_1g1_885) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1244 p (ec83087_6711_1g1_1406 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_856 ec83087_6711_1g1_809) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1301 p (ec83087_6711_1g1_1397 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_914 ec83087_6711_1g1_964) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1313 p (ec83087_6711_1g1_1402 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_841 ec83087_6711_1g1_810) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1354 p (ec83087_6711_1g1_1401 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_1000 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_912 ec83087_6711_1g1_1000) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_912 ec83087_6711_1g1_1000 Bool.false Bool.true (ec83087_6711_1g1_1420 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_842 ec83087_6711_1g1_933) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1338 p (ec83087_6711_1g1_1411 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_812 ec83087_6711_1g1_830) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1393 p (ec83087_6711_1g1_1381 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_966 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_910 ec83087_6711_1g1_966) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_910 ec83087_6711_1g1_966 Bool.false Bool.false (ec83087_6711_1g1_1423 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_795 ec83087_6711_1g1_594) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1412 p (ec83087_6711_1g1_1363 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_981 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_847 ec83087_6711_1g1_981) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_847 ec83087_6711_1g1_981 Bool.true Bool.false (ec83087_6711_1g1_1425 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_821 ec83087_6711_1g1_836) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6711_1g1_1415 p (ec83087_6711_1g1_1369 p hlen)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_834 ec83087_6711_1g1_618) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1409 p (ec83087_6711_1g1_1389 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_6711_1g1_878) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1070 p ec83087_6711_1g1_878 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1428 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_967 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_881 ec83087_6711_1g1_967) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_881 ec83087_6711_1g1_967 Bool.false Bool.false (ec83087_6711_1g1_1429 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_835 ec83087_6711_1g1_959) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1376 p (ec83087_6711_1g1_1417 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_837 ec83087_6711_1g1_916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1378 p (ec83087_6711_1g1_1418 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_986 p) (Nat.add ec83087_6711_1g1_998 ec83087_6711_1g1_1017) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1398 p (ec83087_6711_1g1_1419 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_585 p) (ec83087_6711_1g1_408 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1263 p (ec83087_6711_1g1_1433 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_407 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_407 p)) (ec83087_6711_1g1_408 p) (ec83087_6711_1g1_585 p) (ec83087_6711_1g1_52 (nat_lit 2) (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_365 p) (ec83087_6711_1g1_762 p)) (ec83087_6711_1g1_1434 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6711_1g1_407 p) (ec83087_6711_1g1_368 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_407 p) (ec83087_6711_1g1_1435 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_322 ec83087_6711_1g1_379) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1189 p (ec83087_6711_1g1_1436 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_326 ec83087_6711_1g1_384) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1188 p (ec83087_6711_1g1_1436 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_371 ec83087_6711_1g1_552) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1141 p (ec83087_6711_1g1_1437 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_593 ec83087_6711_1g1_555) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1155 p (ec83087_6711_1g1_1438 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1025 p) (Nat.add ec83087_6711_1g1_676 ec83087_6711_1g1_768) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1032 p ec83087_6711_1g1_676 ec83087_6711_1g1_768 Bool.false Bool.true (ec83087_6711_1g1_1035 p ec83087_6711_1g1_671 Bool.false (nat_lit 1) (ec83087_6711_1g1_1030 p (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_514 p) ec83087_6711_1g1_439 ec83087_6711_1g1_468 (ec83087_6711_1g1_1028 p ec83087_6711_1g1_218 (ec83087_6711_1g1_674 p) (ec83087_6711_1g1_1004 p) (ec83087_6711_1g1_1080 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6711_1g1_1025 p) (ec83087_6711_1g1_504 p) ec83087_6711_1g1_456 (nat_lit 2) (ec83087_6711_1g1_1019 p ec83087_6711_1g1_267 (ec83087_6711_1g1_504 p) (ec83087_6711_1g1_1009 p) (ec83087_6711_1g1_1024 p))) (ec83087_6711_1g1_851 p))) (ec83087_6711_1g1_1440 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1020 p) (Nat.add ec83087_6711_1g1_801 ec83087_6711_1g1_694) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1233 p (ec83087_6711_1g1_1439 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_847 ec83087_6711_1g1_981) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1426 p (ec83087_6711_1g1_1422 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_1016 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_1007 ec83087_6711_1g1_1016) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_1007 ec83087_6711_1g1_1016 Bool.true Bool.false (ec83087_6711_1g1_1443 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_912 ec83087_6711_1g1_1000) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1421 p (ec83087_6711_1g1_1431 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_1042 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_1039 ec83087_6711_1g1_1042) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_1039 ec83087_6711_1g1_1042 Bool.true Bool.true (ec83087_6711_1g1_1445 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_910 ec83087_6711_1g1_966) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1424 p (ec83087_6711_1g1_1432 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_1007 ec83087_6711_1g1_1016) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1444 p (ec83087_6711_1g1_1447 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) ec83087_6711_1g1_1076 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6711_1g1_1057 p) (Nat.add ec83087_6711_1g1_1048 ec83087_6711_1g1_1076) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6711_1g1_1071 p ec83087_6711_1g1_1048 ec83087_6711_1g1_1076 Bool.true Bool.true (ec83087_6711_1g1_1448 p)

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_494 p)) → @LT.lt Real Real.instLT (ec83087_6711_1g1_494 p) (ec83087_6711_1g1_906 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_494 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_494 p) h

omit fit hP hm hL in
private theorem ec83087_6711_1g1_1451_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → Not (@LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_494 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (h : Not (@LE.le Real Real.instLE (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_494 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 7253554917613988073122222702592) ec83087_6711_1g1_337 (ec83087_6711_1g1_911 p) (Nat.add ec83087_6711_1g1_940 ec83087_6711_1g1_945) (ec83087_6711_1g1_928 p ec83087_6711_1g1_940 ec83087_6711_1g1_945 Bool.true Bool.true (ec83087_6711_1g1_928 p ec83087_6711_1g1_808 ec83087_6711_1g1_886 Bool.true Bool.true (ec83087_6711_1g1_928 p ec83087_6711_1g1_755 ec83087_6711_1g1_428 Bool.false Bool.true (ec83087_6711_1g1_926 p ec83087_6711_1g1_747 Bool.false (nat_lit 9830399) (ec83087_6711_1g1_1132 p (ec83087_6711_1g1_39 (nat_lit 3) (nat_lit 0) (ec83087_6711_1g1_366 p) (ec83087_6711_1g1_372 p) ((ec83087_6711_1g1_294 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_390 p) (ec83087_6711_1g1_56 p) (ec83087_6711_1g1_400 p) (ec83087_6711_1g1_3 p))) (ec83087_6711_1g1_1349 p (ec83087_6711_1g1_1449 p (ec83087_6711_1g1_1446 p (ec83087_6711_1g1_1071 p ec83087_6711_1g1_958 ec83087_6711_1g1_1008 Bool.true Bool.false (ec83087_6711_1g1_1071 p ec83087_6711_1g1_788 ec83087_6711_1g1_913 Bool.true Bool.true (ec83087_6711_1g1_1070 p ec83087_6711_1g1_783 Bool.true (nat_lit 25599) (ec83087_6711_1g1_1403 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_1450 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_762 p) (ec83087_6711_1g1_845 p))))) (ec83087_6711_1g1_1427 p hlen)) (ec83087_6711_1g1_1430 p (ec83087_6711_1g1_1071 p ec83087_6711_1g1_902 ec83087_6711_1g1_875 Bool.false Bool.false (ec83087_6711_1g1_1070 p ec83087_6711_1g1_900 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1359 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_6711_1g1_79 p) (ec83087_6711_1g1_868 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec83087_6711_1g1_274 (ec83087_6711_1g1_1014 p) (Nat.add ec83087_6711_1g1_857 ec83087_6711_1g1_872) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_876 p) (nat_lit 0) (ec83087_6711_1g1_295 ec83087_6711_1g1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6711_1g1_1020 p)) (ec83087_6711_1g1_1027 p ec83087_6711_1g1_152 (ec83087_6711_1g1_876 p) (ec83087_6711_1g1_949 p) (ec83087_6711_1g1_1090 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_6711_1g1_1029 p ec83087_6711_1g1_857 ec83087_6711_1g1_872 Bool.true Bool.true (ec83087_6711_1g1_1029 p ec83087_6711_1g1_550 ec83087_6711_1g1_813 Bool.true Bool.false (ec83087_6711_1g1_1182 p (ec83087_6711_1g1_1450 p h)) (ec83087_6711_1g1_1284 p)) (ec83087_6711_1g1_1442 p)))))) (ec83087_6711_1g1_1070 p ec83087_6711_1g1_873 Bool.false (nat_lit 25599) (ec83087_6711_1g1_1416 p (ec83087_6711_1g1_52 (nat_lit 1) (ec83087_6711_1g1_906 p) (ec83087_6711_1g1_876 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_502 p) (ec83087_6711_1g1_906 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6711_1g1_368 p) (ec83087_6711_1g1_502 p) ((ec83087_6711_1g1_362 p).2.2.1 (ec83087_6711_1g1_6 p ec83087_6711_1g1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 25))).1) (ec83087_6711_1g1_845 p)) (ec83087_6711_1g1_1450 p h)) (ec83087_6711_1g1_1169 p (ec83087_6711_1g1_1032 p ec83087_6711_1g1_861 ec83087_6711_1g1_849 Bool.true Bool.true (ec83087_6711_1g1_1032 p ec83087_6711_1g1_548 ec83087_6711_1g1_816 Bool.true Bool.false (ec83087_6711_1g1_1183 p (ec83087_6711_1g1_1450 p h)) (ec83087_6711_1g1_1292 p)) (ec83087_6711_1g1_1441 p))))))))))))))) (ec83087_6711_1g1_926 p ec83087_6711_1g1_373 Bool.true (nat_lit 1813388729403497017985573748735) (ec83087_6711_1g1_929 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6711_1g1_76 (nat_lit 0) ec83087_6711_1g1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6711_1g1_923 p)) (ec83087_6711_1g1_1097 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (ec83087_6711_1g1_1207 p)) (ec83087_6711_1g1_1384 p)) ((by decide +kernel))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_6711_1g1_1451_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_6711_1g1_1451_q842_oai
