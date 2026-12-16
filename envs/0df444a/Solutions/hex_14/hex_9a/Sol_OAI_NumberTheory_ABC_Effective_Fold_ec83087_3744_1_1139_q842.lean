-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_3744_1_1139_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:42.759016+00:00
-- url     : https://prove2.me/submissions/60ae15cf-1745-4acc-b1d5-843a902fd8e9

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
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_26.hex_e5.Def_OAIQ842AE004
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_40.hex_7b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe_q842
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
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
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
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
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

private theorem ec83087_3744_1_24 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec83087_3744_1_31 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec83087_3744_1_45 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec83087_3744_1_97 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 8) (nat_lit 3) (nat_lit 2) ((by decide +kernel))

private theorem ec83087_3744_1_102 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec83087_3744_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_3744_1_86

private theorem ec83087_3744_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_3744_1_86

private theorem ec83087_3744_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_3744_1_86

private theorem ec83087_3744_1_132 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_86), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 s ec83087_3744_1_86 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_3744_1_86

private theorem ec83087_3744_1_141 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_3744_1_86) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_3744_1_86 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_3744_1_86

private theorem ec83087_3744_1_146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_72 p r) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_72 p r) → @LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_3744_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_3744_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_72 p r) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_72 p r) → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_3744_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_3744_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_72 p r) → @LE.le Real Real.instLE (ec83087_3744_1_72 p r) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_72 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_72 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_3744_1_72 p r) L

private theorem ec83087_3744_1_191 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec83087_3744_1_193 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3744_1_194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3744_1_48)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3744_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_3744_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3744_1_48) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3744_1_31 p ec83087_3744_1_48 ((by decide +kernel))).2

private theorem ec83087_3744_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec83087_3744_1_54) (@Nat.cast Real Real.instNatCast (ec83087_3744_1_30 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_q842 ec83087_3744_1_54 (ec83087_3744_1_30 p r) (@OAI.NumberTheory.ABC.Decoder.Root.step_pos (OAI.NumberTheory.ABC.Effective.Params.s p) r)

private theorem ec83087_3744_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_41 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3744_1_41 p) ec83087_3744_1_53)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3744_1_41 p) ec83087_3744_1_53)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_3744_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_41 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_41 p) → @LE.le Real Real.instLE (ec83087_3744_1_41 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3744_1_41 p) ec83087_3744_1_53) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_3744_1_41 p) ec83087_3744_1_53 ((by decide +kernel))).2

private theorem ec83087_3744_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_3744_1_41 p) ec83087_3744_1_53)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_3744_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_41 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3744_1_245 p).2.1

private theorem ec83087_3744_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3744_1_281 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_3744_1_281 p))) (ec83087_3744_1_281 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_3744_1_281 p)

private theorem ec83087_3744_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3744_1_280 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_3744_1_280 p))) (ec83087_3744_1_280 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_3744_1_280 p)

private theorem ec83087_3744_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_3744_1_281 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3744_1_282 p).1

private theorem ec83087_3744_1_297 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec83087_3744_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec83087_3744_1_59)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_3744_1_92 ec83087_3744_1_59 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec83087_3744_1_54)

private theorem ec83087_3744_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_3744_1_258 ec83087_3744_1_39) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_3744_1_39) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_3744_1_39) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_3744_1_258 ec83087_3744_1_39 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_3744_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_3744_1_268 (ec83087_3744_1_41 p)) (ec83087_3744_1_41 p) Bool.false (nat_lit 8) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_3744_1_268 (ec83087_3744_1_41 p) Bool.false (nat_lit 8) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 8))

private theorem ec83087_3744_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_3744_1_333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_333 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_333 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3744_1_333 p))) (And (@LT.lt Real Real.instLT (ec83087_3744_1_333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_3744_1_333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_333 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_3744_1_333 p))) (@LE.le Real Real.instLE (ec83087_3744_1_333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_3744_1_333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_3744_1_333 p)

private theorem ec83087_3744_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_3744_1_333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_333 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3744_1_347 p).1

private theorem ec83087_3744_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_352 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (ec83087_3744_1_352 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_352 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_3744_1_352 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_352 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (ec83087_3744_1_352 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_352 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_3744_1_352 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_3744_1_352 p) → @LE.le Real Real.instLE (ec83087_3744_1_352 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_352 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_352 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false L (ec83087_3744_1_352 p)

private theorem ec83087_3744_1_377 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 ec83087_3744_1_81 ec83087_3744_1_332 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332

private theorem ec83087_3744_1_378 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332

private theorem ec83087_3744_1_382 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332

private theorem ec83087_3744_1_383 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332

private theorem ec83087_3744_1_389 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_379 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_379 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3744_1_379

private theorem ec83087_3744_1_392 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_379 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_3744_1_379

private theorem ec83087_3744_1_394 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_379

private theorem ec83087_3744_1_403 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366

private theorem ec83087_3744_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366

private theorem ec83087_3744_1_407 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366 ec83087_3744_1_49 ec83087_3744_1_366 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366

private theorem ec83087_3744_1_419 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_406 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_3744_1_406

private theorem ec83087_3744_1_423 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_406

private theorem ec83087_3744_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p)

private theorem ec83087_3744_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_51 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p)

private theorem ec83087_3744_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p) ec83087_3744_1_51 (ec83087_3744_1_425 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p)

private theorem ec83087_3744_1_465 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409

private theorem ec83087_3744_1_469 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 ec83087_3744_1_143 ec83087_3744_1_409 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409

private theorem ec83087_3744_1_472 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_143 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409

private theorem ec83087_3744_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_143 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409

private theorem ec83087_3744_1_475 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_470 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_470 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3744_1_470

private theorem ec83087_3744_1_476 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_470 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_470

private theorem ec83087_3744_1_477 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_470 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_470 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_470 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3744_1_470

private theorem ec83087_3744_1_478 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_92 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 ec83087_3744_1_92 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_3744_1_92 ec83087_3744_1_59 ec83087_3744_1_297)

private theorem ec83087_3744_1_479 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_3744_1_470

private theorem ec83087_3744_1_480 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_470

private theorem ec83087_3744_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434

private theorem ec83087_3744_1_482 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 ec83087_3744_1_89 ec83087_3744_1_434 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434

private theorem ec83087_3744_1_483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434

private theorem ec83087_3744_1_485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436

private theorem ec83087_3744_1_487 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 ec83087_3744_1_79 ec83087_3744_1_436 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436

private theorem ec83087_3744_1_488 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436

private theorem ec83087_3744_1_491 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436

private theorem ec83087_3744_1_492 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434

private theorem ec83087_3744_1_496 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_495 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_3744_1_495

private theorem ec83087_3744_1_497 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_495 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_495

private theorem ec83087_3744_1_498 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_486 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_486 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3744_1_486

private theorem ec83087_3744_1_499 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_486

private theorem ec83087_3744_1_500 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_486 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_3744_1_486

private theorem ec83087_3744_1_501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 ec83087_3744_1_46 ec83087_3744_1_450 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450

private theorem ec83087_3744_1_503 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450

private theorem ec83087_3744_1_508 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450

private theorem ec83087_3744_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) ec83087_3744_1_74 (ec83087_3744_1_464 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p)

private theorem ec83087_3744_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_74 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p)

private theorem ec83087_3744_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_74 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p)

private theorem ec83087_3744_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p)

private theorem ec83087_3744_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_519 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_519 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3744_1_519 p)

private theorem ec83087_3744_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_519 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_519 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3744_1_519 p)

private theorem ec83087_3744_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_519 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_519 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3744_1_519 p)

private theorem ec83087_3744_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_3744_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_3744_1_194 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3744_1_284 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_3744_1_296 p) (ec83087_3744_1_24 p))

private theorem ec83087_3744_1_549 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3744_1_360) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_3744_1_360 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_3744_1_327

private theorem ec83087_3744_1_555 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_59) ec83087_3744_1_167 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_3744_1_59)) (Nat.mul n ec83087_3744_1_167) :=
  ec83087_3744_1_480 ec83087_3744_1_59 ec83087_3744_1_167

private theorem ec83087_3744_1_556 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531 d t :=
  ec83087_3744_1_113 ec83087_3744_1_531

private theorem ec83087_3744_1_557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_86 d) :=
  ec83087_3744_1_118 ec83087_3744_1_531

private theorem ec83087_3744_1_558 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531 ec83087_3744_1_86 ec83087_3744_1_531 :=
  ec83087_3744_1_132 ec83087_3744_1_531

private theorem ec83087_3744_1_559 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_86 d) :=
  ec83087_3744_1_122 ec83087_3744_1_531

private theorem ec83087_3744_1_562 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_560 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_3744_1_560

private theorem ec83087_3744_1_564 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_3744_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_560

private theorem ec83087_3744_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p) ec83087_3744_1_86 (ec83087_3744_1_543 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_132 (ec83087_3744_1_543 p)

private theorem ec83087_3744_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_113 (ec83087_3744_1_543 p)

private theorem ec83087_3744_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_86 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_122 (ec83087_3744_1_543 p)

private theorem ec83087_3744_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_86 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_118 (ec83087_3744_1_543 p)

private theorem ec83087_3744_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_566 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_566 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3744_1_566 p)

private theorem ec83087_3744_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_566 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_566 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3744_1_566 p)

private theorem ec83087_3744_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero L :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3744_1_267 p) L (ec83087_3744_1_536 p) hL

private theorem ec83087_3744_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_114 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)

private theorem ec83087_3744_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_114 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)

private theorem ec83087_3744_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)

private theorem ec83087_3744_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) ec83087_3744_1_114 (ec83087_3744_1_576 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)

private theorem ec83087_3744_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_589 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3744_1_589 p)

private theorem ec83087_3744_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3744_1_589 p)

private theorem ec83087_3744_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3744_1_589 p)

private theorem ec83087_3744_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_589 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_589 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3744_1_589 p)

private theorem ec83087_3744_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3744_1_589 p)

private theorem ec83087_3744_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 ec83087_3744_1_33 ec83087_3744_1_271 :=
  ec83087_3744_1_383 ec83087_3744_1_33 ec83087_3744_1_28 ec83087_3744_1_271 ec83087_3744_1_377

private theorem ec83087_3744_1_630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366 ec83087_3744_1_20 ec83087_3744_1_154 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366 ec83087_3744_1_20 ec83087_3744_1_277 ec83087_3744_1_154 ec83087_3744_1_407

private theorem ec83087_3744_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p) ec83087_3744_1_11 (ec83087_3744_1_362 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p) ec83087_3744_1_11 (ec83087_3744_1_41 p) (ec83087_3744_1_362 p) (ec83087_3744_1_456 p)

private theorem ec83087_3744_1_657 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 ec83087_3744_1_84 ec83087_3744_1_335 :=
  ec83087_3744_1_465 ec83087_3744_1_84 ec83087_3744_1_27 ec83087_3744_1_335 ec83087_3744_1_469

private theorem ec83087_3744_1_662 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 ec83087_3744_1_52 ec83087_3744_1_364 :=
  ec83087_3744_1_488 ec83087_3744_1_52 ec83087_3744_1_28 ec83087_3744_1_364 ec83087_3744_1_487

private theorem ec83087_3744_1_663 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 ec83087_3744_1_44 ec83087_3744_1_365 :=
  ec83087_3744_1_481 ec83087_3744_1_44 ec83087_3744_1_25 ec83087_3744_1_365 ec83087_3744_1_482

private theorem ec83087_3744_1_666 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 ec83087_3744_1_17 ec83087_3744_1_152 :=
  ec83087_3744_1_383 ec83087_3744_1_17 ec83087_3744_1_27 ec83087_3744_1_152 ec83087_3744_1_614

private theorem ec83087_3744_1_667 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 ec83087_3744_1_2 ec83087_3744_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 ec83087_3744_1_2 ec83087_3744_1_360 ec83087_3744_1_172 ec83087_3744_1_501

private theorem ec83087_3744_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) ec83087_3744_1_50 (ec83087_3744_1_293 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_521 p ec83087_3744_1_50 (ec83087_3744_1_299 p) (ec83087_3744_1_293 p) (ec83087_3744_1_515 p)

private theorem ec83087_3744_1_679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_3744_1_72 p r) L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ (ec83087_3744_1_146 p L r).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_92 (ec83087_3744_1_72 p r) ec83087_3744_1_478 (ec83087_3744_1_227 p r)) (ec83087_3744_1_580 p L hL)

private theorem ec83087_3744_1_688 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531 ec83087_3744_1_42 ec83087_3744_1_272 :=
  ec83087_3744_1_556 ec83087_3744_1_42 ec83087_3744_1_371 ec83087_3744_1_272 ec83087_3744_1_558

private theorem ec83087_3744_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p) ec83087_3744_1_42 (ec83087_3744_1_292 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_569 p ec83087_3744_1_42 ec83087_3744_1_371 (ec83087_3744_1_292 p) (ec83087_3744_1_567 p)

private theorem ec83087_3744_1_696 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 ec83087_3744_1_55 ec83087_3744_1_270 :=
  ec83087_3744_1_465 ec83087_3744_1_55 ec83087_3744_1_26 ec83087_3744_1_270 ec83087_3744_1_657

private theorem ec83087_3744_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_153 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)

private theorem ec83087_3744_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)

private theorem ec83087_3744_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_153 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)

private theorem ec83087_3744_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)

private theorem ec83087_3744_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_699 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_699 p L r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3744_1_699 p L r)

private theorem ec83087_3744_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3744_1_699 p L r)

private theorem ec83087_3744_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_699 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_699 p L r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3744_1_699 p L r)

private theorem ec83087_3744_1_706 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 ec83087_3744_1_10 ec83087_3744_1_158 :=
  ec83087_3744_1_481 ec83087_3744_1_10 ec83087_3744_1_277 ec83087_3744_1_158 ec83087_3744_1_663

private theorem ec83087_3744_1_707 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 ec83087_3744_1_13 ec83087_3744_1_178 :=
  ec83087_3744_1_488 ec83087_3744_1_13 ec83087_3744_1_277 ec83087_3744_1_178 ec83087_3744_1_662

private theorem ec83087_3744_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) ec83087_3744_1_6 ec83087_3744_1_164 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_521 p ec83087_3744_1_6 (ec83087_3744_1_88 p) ec83087_3744_1_164 (ec83087_3744_1_675 p)

private theorem ec83087_3744_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) ec83087_3744_1_76 ec83087_3744_1_449 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_590 p ec83087_3744_1_76 (ec83087_3744_1_299 p) ec83087_3744_1_449 (ec83087_3744_1_591 p)

private theorem ec83087_3744_1_715 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 ec83087_3744_1_531 ec83087_3744_1_9 ec83087_3744_1_151 :=
  ec83087_3744_1_556 ec83087_3744_1_9 ec83087_3744_1_26 ec83087_3744_1_151 ec83087_3744_1_688

private theorem ec83087_3744_1_720 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 ec83087_3744_1_5 ec83087_3744_1_174 :=
  ec83087_3744_1_465 ec83087_3744_1_5 ec83087_3744_1_25 ec83087_3744_1_174 ec83087_3744_1_696

private theorem ec83087_3744_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_3744_1_86 (ec83087_3744_1_543 p) ec83087_3744_1_9 (ec83087_3744_1_192 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_569 p ec83087_3744_1_9 ec83087_3744_1_59 (ec83087_3744_1_192 p) (ec83087_3744_1_691 p)

private theorem ec83087_3744_1_726 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_143 (nat_lit 1)) :=
  ec83087_3744_1_474 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_3744_1_720

private theorem ec83087_3744_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) ec83087_3744_1_40 ec83087_3744_1_300 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_590 p ec83087_3744_1_40 ec83087_3744_1_277 ec83087_3744_1_300 (ec83087_3744_1_710 p)

private theorem ec83087_3744_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) ec83087_3744_1_19 ec83087_3744_1_168 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_590 p ec83087_3744_1_19 ec83087_3744_1_109 ec83087_3744_1_168 (ec83087_3744_1_734 p)

private theorem ec83087_3744_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)

private theorem ec83087_3744_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)

private theorem ec83087_3744_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)

private theorem ec83087_3744_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2470228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2470228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2470228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)

private theorem ec83087_3744_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3744_1_748 p L r)

private theorem ec83087_3744_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p)) ec83087_3744_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_114 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_588 p (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_3744_1_742 p)

private theorem ec83087_3744_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_25) ec83087_3744_1_439 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_3744_1_25)) (Nat.mul n ec83087_3744_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_759 p L r ec83087_3744_1_25 ec83087_3744_1_439

private theorem ec83087_3744_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) ec83087_3744_1_277 ec83087_3744_1_402 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_3744_1_277) (Nat.mul n ec83087_3744_1_402) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_762 p L r ec83087_3744_1_277 ec83087_3744_1_402

private theorem ec83087_3744_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) ec83087_3744_1_139 (ec83087_3744_1_683 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_698 p L r ec83087_3744_1_139 (ec83087_3744_1_238 p L r) (ec83087_3744_1_683 p L r) (ec83087_3744_1_701 p L r)

private theorem ec83087_3744_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)

private theorem ec83087_3744_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_375 (ec83087_3744_1_773 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)

private theorem ec83087_3744_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)

private theorem ec83087_3744_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76059036013693764028385134178610708480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76059036013693764028385134178610708480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76059036013693764028385134178610708480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)

private theorem ec83087_3744_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_3744_1_775 p L)

private theorem ec83087_3744_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) ec83087_3744_1_59 ec83087_3744_1_399 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_3744_1_59) (Nat.mul n ec83087_3744_1_399) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_781 p L ec83087_3744_1_59 ec83087_3744_1_399

private theorem ec83087_3744_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) ec83087_3744_1_75 (ec83087_3744_1_651 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_698 p L r ec83087_3744_1_75 (ec83087_3744_1_410 p L) (ec83087_3744_1_651 p L r) (ec83087_3744_1_772 p L r)

private theorem ec83087_3744_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) ec83087_3744_1_38 (ec83087_3744_1_624 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_698 p L r ec83087_3744_1_38 (ec83087_3744_1_266 p) (ec83087_3744_1_624 p L r) (ec83087_3744_1_790 p L r)

private theorem ec83087_3744_1_795 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_3744_1_46 ec83087_3744_1_450 (Nat.add ec83087_3744_1_190 ec83087_3744_1_262) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_360 (nat_lit 0) (ec83087_3744_1_68 ec83087_3744_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_3744_1_505) (ec83087_3744_1_503 ec83087_3744_1_2 ec83087_3744_1_360 ec83087_3744_1_172 ec83087_3744_1_501) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3744_1_505 ec83087_3744_1_190 ec83087_3744_1_262 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3744_1_505 ec83087_3744_1_133 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_505 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 (nat_lit 0) ec83087_3744_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_3744_1_505) (ec83087_3744_1_508 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3744_1_667) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3744_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_3744_1_59) ec83087_3744_1_360 ec83087_3744_1_128 ec83087_3744_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_3744_1_505 ec83087_3744_1_59 ec83087_3744_1_78 (nat_lit 10000000000) (ec83087_3744_1_503 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_3744_1_667)) (ec83087_3744_1_508 ec83087_3744_1_2 ec83087_3744_1_360 ec83087_3744_1_172 ec83087_3744_1_501) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_3744_1_360 ec83087_3744_1_59 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_3744_1_327)))

private theorem ec83087_3744_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3744_1_41 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_360 (ec83087_3744_1_41 p) ec83087_3744_1_795 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec83087_3744_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_3744_1_360) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_41 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_3744_1_360 (ec83087_3744_1_41 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_3744_1_795

private theorem ec83087_3744_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_333 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_41 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 8) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_3744_1_333 p) (ec83087_3744_1_41 p) Bool.false (nat_lit 8) (nat_lit 1) (ec83087_3744_1_331 p) ((by decide +kernel))).1 (ec83087_3744_1_796 p)

private theorem ec83087_3744_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_349 (ec83087_3744_1_743 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_349 (ec83087_3744_1_22 L) (ec83087_3744_1_743 p L r) (ec83087_3744_1_749 p L r)

private theorem ec83087_3744_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) ec83087_3744_1_1 (ec83087_3744_1_429 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_698 p L r ec83087_3744_1_1 (ec83087_3744_1_533 p L r) (ec83087_3744_1_429 p L) (ec83087_3744_1_794 p L r)

private theorem ec83087_3744_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)) (ec83087_3744_1_396 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_153 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_700 p L r (nat_lit 1) (ec83087_3744_1_396 p L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec83087_3744_1_800 p L r)

private theorem ec83087_3744_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_368 (ec83087_3744_1_771 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_368 (ec83087_3744_1_281 p) (ec83087_3744_1_771 p L) (ec83087_3744_1_777 p L)

private theorem ec83087_3744_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_334 (ec83087_3744_1_739 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_334 (ec83087_3744_1_124 p r) (ec83087_3744_1_739 p L r) (ec83087_3744_1_799 p L r)

private theorem ec83087_3744_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ (ec83087_3744_1_370 p L).1 (ec83087_3744_1_580 p L hL) ((ec83087_3744_1_347 p).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 36) ec83087_3744_1_51 (ec83087_3744_1_425 p) (Nat.add ec83087_3744_1_225 ec83087_3744_1_260) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3744_1_333 p) (nat_lit 0) (ec83087_3744_1_61 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_3744_1_459 p)) (ec83087_3744_1_455 p (nat_lit 1) (ec83087_3744_1_333 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec83087_3744_1_655 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3744_1_459 p) ec83087_3744_1_225 ec83087_3744_1_260 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3744_1_459 p) ec83087_3744_1_157 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3744_1_459 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_3744_1_41 p) (nat_lit 0) ec83087_3744_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_3744_1_459 p)) (ec83087_3744_1_454 p ec83087_3744_1_11 (ec83087_3744_1_41 p) (ec83087_3744_1_362 p) (ec83087_3744_1_456 p)) (ec83087_3744_1_796 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3744_1_459 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec83087_3744_1_41 p)) (ec83087_3744_1_333 p) ec83087_3744_1_183 ec83087_3744_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3744_1_459 p) (ec83087_3744_1_41 p) ec83087_3744_1_135 (nat_lit 8) (ec83087_3744_1_455 p ec83087_3744_1_11 (ec83087_3744_1_41 p) (ec83087_3744_1_362 p) (ec83087_3744_1_456 p))) (ec83087_3744_1_454 p (nat_lit 1) (ec83087_3744_1_333 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec83087_3744_1_655 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_3744_1_333 p) (ec83087_3744_1_41 p) Bool.false (nat_lit 8) (nat_lit 0) (ec83087_3744_1_331 p))))))

private theorem ec83087_3744_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) L (ec83087_3744_1_352 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_3744_1_352 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ (ec83087_3744_1_370 p L).2.2.2.2.2.2.2.2.2.2.1 (ec83087_3744_1_804 p L hL)

private theorem ec83087_3744_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_355 (ec83087_3744_1_764 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_355 (ec83087_3744_1_301 p) (ec83087_3744_1_764 p L) (ec83087_3744_1_802 p L)

private theorem ec83087_3744_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_323 (ec83087_3744_1_737 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_323 ec83087_3744_1_28 (ec83087_3744_1_737 p L r) (ec83087_3744_1_803 p L r)

private theorem ec83087_3744_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_317 (ec83087_3744_1_733 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_317 (ec83087_3744_1_251 p L r) (ec83087_3744_1_733 p L) (ec83087_3744_1_807 p L r)

private theorem ec83087_3744_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_280 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_341) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_341 (ec83087_3744_1_280 p) (ec83087_3744_1_745 p L) (ec83087_3744_1_806 p L)

private theorem ec83087_3744_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_341 (ec83087_3744_1_745 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_341 (ec83087_3744_1_280 p) (ec83087_3744_1_745 p L) (ec83087_3744_1_806 p L)

private theorem ec83087_3744_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_309 (ec83087_3744_1_729 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_309 ec83087_3744_1_27 (ec83087_3744_1_729 p L) (ec83087_3744_1_808 p L r)

private theorem ec83087_3744_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_336 (ec83087_3744_1_740 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_336 (ec83087_3744_1_305 p) (ec83087_3744_1_740 p L) (ec83087_3744_1_810 p L)

private theorem ec83087_3744_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_288 (ec83087_3744_1_721 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_288 (ec83087_3744_1_408 p L) (ec83087_3744_1_721 p) (ec83087_3744_1_811 p L r)

private theorem ec83087_3744_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_322 (ec83087_3744_1_738 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_322 (ec83087_3744_1_22 L) (ec83087_3744_1_738 p L) (ec83087_3744_1_812 p L)

private theorem ec83087_3744_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_276 (ec83087_3744_1_713 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_276 ec83087_3744_1_26 (ec83087_3744_1_713 p) (ec83087_3744_1_813 p L r)

private theorem ec83087_3744_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_263 (ec83087_3744_1_708 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_263 ec83087_3744_1_145 (ec83087_3744_1_708 p) (ec83087_3744_1_815 p L r)

private theorem ec83087_3744_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_316 (ec83087_3744_1_732 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_316 (ec83087_3744_1_408 p L) (ec83087_3744_1_732 p) (ec83087_3744_1_814 p L)

private theorem ec83087_3744_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_255 (ec83087_3744_1_695 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_255 (ec83087_3744_1_88 p) (ec83087_3744_1_695 p) (ec83087_3744_1_816 p L r)

private theorem ec83087_3744_1_819 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_470 (Nat.add ec83087_3744_1_340 ec83087_3744_1_579) (Bool.or Bool.true Bool.true) :=
  ec83087_3744_1_477 ec83087_3744_1_340 ec83087_3744_1_579 Bool.true Bool.true (ec83087_3744_1_475 ec83087_3744_1_324 Bool.true (nat_lit 12799) (ec83087_3744_1_476 ec83087_3744_1_91 ec83087_3744_1_56 ec83087_3744_1_211 ec83087_3744_1_242 (ec83087_3744_1_555 (nat_lit 69) ec83087_3744_1_726) (ec83087_3744_1_479 ec83087_3744_1_25 ec83087_3744_1_206 (nat_lit 100) (ec83087_3744_1_472 ec83087_3744_1_5 ec83087_3744_1_25 ec83087_3744_1_174 ec83087_3744_1_696)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_3744_1_89 ec83087_3744_1_434 (Nat.add ec83087_3744_1_307 ec83087_3744_1_318) ec83087_3744_1_91 ec83087_3744_1_56 (Nat.mul (nat_lit 69) ec83087_3744_1_117) (Nat.mul (nat_lit 100) ec83087_3744_1_197) (ec83087_3744_1_496 ec83087_3744_1_59 ec83087_3744_1_117 (nat_lit 69) (ec83087_3744_1_492 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_3744_1_706)) (ec83087_3744_1_497 ec83087_3744_1_25 ec83087_3744_1_197 (nat_lit 100) (ec83087_3744_1_483 ec83087_3744_1_44 ec83087_3744_1_25 ec83087_3744_1_365 ec83087_3744_1_482)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3744_1_495 ec83087_3744_1_307 ec83087_3744_1_318 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_495 ec83087_3744_1_91 ec83087_3744_1_289 ec83087_3744_1_161 ec83087_3744_1_200 (ec83087_3744_1_497 ec83087_3744_1_59 ec83087_3744_1_134 (nat_lit 69) (ec83087_3744_1_483 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_3744_1_706)) (ec83087_3744_1_496 ec83087_3744_1_277 ec83087_3744_1_156 (nat_lit 100) (ec83087_3744_1_492 ec83087_3744_1_10 ec83087_3744_1_277 ec83087_3744_1_158 ec83087_3744_1_663)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3744_1_495 ec83087_3744_1_310 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3744_1_495 ec83087_3744_1_277 ec83087_3744_1_25 ec83087_3744_1_159 ec83087_3744_1_224 (ec83087_3744_1_483 ec83087_3744_1_10 ec83087_3744_1_277 ec83087_3744_1_158 ec83087_3744_1_663) (ec83087_3744_1_492 ec83087_3744_1_44 ec83087_3744_1_25 ec83087_3744_1_365 ec83087_3744_1_482) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_3744_1_477 ec83087_3744_1_361 ec83087_3744_1_453 Bool.true Bool.false (ec83087_3744_1_475 ec83087_3744_1_342 Bool.true (nat_lit 99) (ec83087_3744_1_476 ec83087_3744_1_95 ec83087_3744_1_65 ec83087_3744_1_223 ec83087_3744_1_261 (ec83087_3744_1_555 (nat_lit 20493) ec83087_3744_1_726) (ec83087_3744_1_479 ec83087_3744_1_27 ec83087_3744_1_250 (nat_lit 1280) (ec83087_3744_1_472 ec83087_3744_1_84 ec83087_3744_1_27 ec83087_3744_1_335 ec83087_3744_1_469)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_3744_1_81 ec83087_3744_1_332 (Nat.add ec83087_3744_1_329 ec83087_3744_1_330) ec83087_3744_1_95 ec83087_3744_1_65 (Nat.mul (nat_lit 20493) ec83087_3744_1_119) (Nat.mul (nat_lit 1280) ec83087_3744_1_184) (ec83087_3744_1_392 ec83087_3744_1_59 ec83087_3744_1_119 (nat_lit 20493) (ec83087_3744_1_378 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_3744_1_666)) (ec83087_3744_1_394 ec83087_3744_1_27 ec83087_3744_1_184 (nat_lit 1280) (ec83087_3744_1_382 ec83087_3744_1_17 ec83087_3744_1_27 ec83087_3744_1_152 ec83087_3744_1_614)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3744_1_379 ec83087_3744_1_329 ec83087_3744_1_330 Bool.true Bool.false (ec83087_3744_1_389 ec83087_3744_1_313 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_379 ec83087_3744_1_95 ec83087_3744_1_64 ec83087_3744_1_179 ec83087_3744_1_241 (ec83087_3744_1_394 ec83087_3744_1_59 ec83087_3744_1_123 (nat_lit 20493) (ec83087_3744_1_382 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_3744_1_666)) (ec83087_3744_1_392 ec83087_3744_1_28 ec83087_3744_1_195 (nat_lit 12800) (ec83087_3744_1_378 ec83087_3744_1_33 ec83087_3744_1_28 ec83087_3744_1_271 ec83087_3744_1_377)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_3744_1_79 ec83087_3744_1_436 (Nat.add ec83087_3744_1_320 ec83087_3744_1_339) ec83087_3744_1_95 ec83087_3744_1_64 (Nat.mul (nat_lit 20493) ec83087_3744_1_137) (Nat.mul (nat_lit 12800) ec83087_3744_1_209) (ec83087_3744_1_500 ec83087_3744_1_59 ec83087_3744_1_137 (nat_lit 20493) (ec83087_3744_1_485 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_3744_1_707)) (ec83087_3744_1_499 ec83087_3744_1_28 ec83087_3744_1_209 (nat_lit 12800) (ec83087_3744_1_491 ec83087_3744_1_52 ec83087_3744_1_28 ec83087_3744_1_364 ec83087_3744_1_487)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3744_1_486 ec83087_3744_1_320 ec83087_3744_1_339 Bool.true Bool.false (ec83087_3744_1_498 ec83087_3744_1_308 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_486 ec83087_3744_1_91 ec83087_3744_1_289 ec83087_3744_1_181 ec83087_3744_1_199 (ec83087_3744_1_499 ec83087_3744_1_59 ec83087_3744_1_129 (nat_lit 69) (ec83087_3744_1_491 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_3744_1_707)) (ec83087_3744_1_500 ec83087_3744_1_277 ec83087_3744_1_170 (nat_lit 100) (ec83087_3744_1_485 ec83087_3744_1_13 ec83087_3744_1_277 ec83087_3744_1_178 ec83087_3744_1_662)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_3744_1_498 ec83087_3744_1_326 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_3744_1_486 ec83087_3744_1_283 ec83087_3744_1_70 ec83087_3744_1_215 ec83087_3744_1_229 (ec83087_3744_1_499 ec83087_3744_1_277 ec83087_3744_1_162 (nat_lit 594) (ec83087_3744_1_491 ec83087_3744_1_13 ec83087_3744_1_277 ec83087_3744_1_178 ec83087_3744_1_662)) (ec83087_3744_1_500 ec83087_3744_1_28 ec83087_3744_1_204 (nat_lit 256) (ec83087_3744_1_485 ec83087_3744_1_52 ec83087_3744_1_28 ec83087_3744_1_364 ec83087_3744_1_487)) ec83087_3744_1_193)))))) (ec83087_3744_1_389 ec83087_3744_1_314 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3744_1_379 ec83087_3744_1_60 ec83087_3744_1_27 ec83087_3744_1_244 ec83087_3744_1_176 (ec83087_3744_1_394 ec83087_3744_1_28 ec83087_3744_1_205 (nat_lit 10) (ec83087_3744_1_382 ec83087_3744_1_33 ec83087_3744_1_28 ec83087_3744_1_271 ec83087_3744_1_377)) (ec83087_3744_1_378 ec83087_3744_1_17 ec83087_3744_1_27 ec83087_3744_1_152 ec83087_3744_1_614) ec83087_3744_1_102)))))) (ec83087_3744_1_475 ec83087_3744_1_441 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3744_1_470 ec83087_3744_1_173 ec83087_3744_1_26 ec83087_3744_1_346 ec83087_3744_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_3744_1_470 ec83087_3744_1_67 ec83087_3744_1_27 ec83087_3744_1_228 ec83087_3744_1_256 (ec83087_3744_1_480 ec83087_3744_1_25 ec83087_3744_1_198 (nat_lit 10) (ec83087_3744_1_474 ec83087_3744_1_5 ec83087_3744_1_25 ec83087_3744_1_174 ec83087_3744_1_696)) (ec83087_3744_1_474 ec83087_3744_1_84 ec83087_3744_1_27 ec83087_3744_1_335 ec83087_3744_1_469)) (ec83087_3744_1_472 ec83087_3744_1_55 ec83087_3744_1_26 ec83087_3744_1_270 ec83087_3744_1_657) ec83087_3744_1_191)))

private theorem ec83087_3744_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_274 p) ec83087_3744_1_484 → @LE.le Real Real.instLE (ec83087_3744_1_408 p L) (ec83087_3744_1_274 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_539 ec83087_3744_1_484) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_784 p L (ec83087_3744_1_408 p L) (ec83087_3744_1_274 p) ec83087_3744_1_539 ec83087_3744_1_484 (ec83087_3744_1_778 p L ec83087_3744_1_316 (ec83087_3744_1_408 p L) (ec83087_3744_1_732 p) (ec83087_3744_1_814 p L))

private theorem ec83087_3744_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_303 (ec83087_3744_1_77 p) (ec83087_3744_1_727 p) (ec83087_3744_1_817 p L)

private theorem ec83087_3744_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_303 (ec83087_3744_1_727 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_303 (ec83087_3744_1_77 p) (ec83087_3744_1_727 p) (ec83087_3744_1_817 p L)

private theorem ec83087_3744_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_77 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_303) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_303 (ec83087_3744_1_77 p) (ec83087_3744_1_727 p) (ec83087_3744_1_817 p L)

private theorem ec83087_3744_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_32) ec83087_3744_1_431 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_88 p) ec83087_3744_1_32)) (Nat.add ec83087_3744_1_461 ec83087_3744_1_431) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_757 p L r (ec83087_3744_1_88 p) ec83087_3744_1_32 ec83087_3744_1_461 ec83087_3744_1_431 (ec83087_3744_1_751 p L r ec83087_3744_1_255 (ec83087_3744_1_88 p) (ec83087_3744_1_695 p) (ec83087_3744_1_816 p L r))

private theorem ec83087_3744_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_233 (ec83087_3744_1_673 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_233 ec83087_3744_1_371 (ec83087_3744_1_673 p) (ec83087_3744_1_818 p L r)

private theorem ec83087_3744_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) ec83087_3744_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 ec83087_3744_1_233) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r ec83087_3744_1_233 ec83087_3744_1_371 (ec83087_3744_1_673 p) (ec83087_3744_1_818 p L r)

private theorem ec83087_3744_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_371) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 ec83087_3744_1_233) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r ec83087_3744_1_233 ec83087_3744_1_371 (ec83087_3744_1_673 p) (ec83087_3744_1_818 p L r)

private theorem ec83087_3744_1_828 :
    @LT.lt Real Real.instLT ec83087_3744_1_101 ec83087_3744_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_3744_1_143 ec83087_3744_1_409 (Nat.add ec83087_3744_1_340 ec83087_3744_1_579) ec83087_3744_1_101 ec83087_3744_1_62 (Nat.mul (nat_lit 5865) ec83087_3744_1_165) (Nat.mul (nat_lit 256) ec83087_3744_1_240) (ec83087_3744_1_479 ec83087_3744_1_59 ec83087_3744_1_165 (nat_lit 5865) (ec83087_3744_1_472 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_3744_1_720)) (ec83087_3744_1_480 ec83087_3744_1_26 ec83087_3744_1_240 (nat_lit 256) (ec83087_3744_1_474 ec83087_3744_1_55 ec83087_3744_1_26 ec83087_3744_1_270 ec83087_3744_1_657)) (nat_lit 499) ((by decide +kernel)) ec83087_3744_1_819

private theorem ec83087_3744_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3744_1_77 p))) (Nat.mul (nat_lit 10000) ec83087_3744_1_528) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_782 p L (ec83087_3744_1_77 p) ec83087_3744_1_528 (nat_lit 10000) (ec83087_3744_1_823 p L)

private theorem ec83087_3744_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (ec83087_3744_1_88 p) ec83087_3744_1_462 → @LE.le Real Real.instLE ec83087_3744_1_371 (ec83087_3744_1_88 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_445 ec83087_3744_1_462) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_760 p L r ec83087_3744_1_371 (ec83087_3744_1_88 p) ec83087_3744_1_445 ec83087_3744_1_462 (ec83087_3744_1_827 p L r)

private theorem ec83087_3744_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_202 (ec83087_3744_1_661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_202 ec83087_3744_1_25 (ec83087_3744_1_661 p) (ec83087_3744_1_825 p L r)

private theorem ec83087_3744_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 ec83087_3744_1_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r ec83087_3744_1_202 ec83087_3744_1_25 (ec83087_3744_1_661 p) (ec83087_3744_1_825 p L r)

private theorem ec83087_3744_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) ec83087_3744_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 ec83087_3744_1_202) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r ec83087_3744_1_202 ec83087_3744_1_25 (ec83087_3744_1_661 p) (ec83087_3744_1_825 p L r)

private theorem ec83087_3744_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real (ec83087_3744_1_251 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_124 p r) (ec83087_3744_1_22 L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_646 ec83087_3744_1_522) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_124 p r) (ec83087_3744_1_22 L)) (ec83087_3744_1_251 p L r) ec83087_3744_1_646 ec83087_3744_1_522 (ec83087_3744_1_757 p L r (ec83087_3744_1_124 p r) (ec83087_3744_1_22 L) ec83087_3744_1_537 ec83087_3744_1_547 (ec83087_3744_1_751 p L r ec83087_3744_1_334 (ec83087_3744_1_124 p r) (ec83087_3744_1_739 p L r) (ec83087_3744_1_799 p L r)) (ec83087_3744_1_751 p L r ec83087_3744_1_349 (ec83087_3744_1_22 L) (ec83087_3744_1_743 p L r) (ec83087_3744_1_749 p L r))) (ec83087_3744_1_752 p L r ec83087_3744_1_317 (ec83087_3744_1_251 p L r) (ec83087_3744_1_733 p L) (ec83087_3744_1_807 p L r))

private theorem ec83087_3744_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_298 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_294) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_294 (ec83087_3744_1_298 p) (ec83087_3744_1_723 p) (ec83087_3744_1_822 p L)

private theorem ec83087_3744_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_294 (ec83087_3744_1_723 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_294 (ec83087_3744_1_298 p) (ec83087_3744_1_723 p) (ec83087_3744_1_822 p L)

private theorem ec83087_3744_1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_294) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_294 (ec83087_3744_1_298 p) (ec83087_3744_1_723 p) (ec83087_3744_1_822 p L)

private theorem ec83087_3744_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real ec83087_3744_1_27 ec83087_3744_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_540 ec83087_3744_1_513) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r ec83087_3744_1_60 ec83087_3744_1_27 ec83087_3744_1_540 ec83087_3744_1_513 (ec83087_3744_1_759 p L r ec83087_3744_1_28 ec83087_3744_1_530 (nat_lit 10) (ec83087_3744_1_751 p L r ec83087_3744_1_323 ec83087_3744_1_28 (ec83087_3744_1_737 p L r) (ec83087_3744_1_803 p L r))) (ec83087_3744_1_752 p L r ec83087_3744_1_309 ec83087_3744_1_27 (ec83087_3744_1_729 p L) (ec83087_3744_1_808 p L r))

private theorem ec83087_3744_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_540 ec83087_3744_1_513) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_838 p L r ec83087_3744_1_102

private theorem ec83087_3744_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_646 ec83087_3744_1_522) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_834 p L r ((ec83087_3744_1_146 p L r).2.2.2.2.2.2.2.2.2.2.1 (ec83087_3744_1_679 p L hL r))

private theorem ec83087_3744_1_841 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_560 (Nat.add ec83087_3744_1_182 ec83087_3744_1_221) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_560 ec83087_3744_1_101 ec83087_3744_1_62 ec83087_3744_1_182 ec83087_3744_1_221 (ec83087_3744_1_564 ec83087_3744_1_59 ec83087_3744_1_131 (nat_lit 5865) (ec83087_3744_1_559 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_3744_1_715)) (ec83087_3744_1_562 ec83087_3744_1_26 ec83087_3744_1_166 (nat_lit 256) (ec83087_3744_1_557 ec83087_3744_1_9 ec83087_3744_1_26 ec83087_3744_1_151 ec83087_3744_1_688)) ec83087_3744_1_828

private theorem ec83087_3744_1_842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3744_1_25)) (Nat.mul (nat_lit 3) ec83087_3744_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_768 p L r (nat_lit 3) (ec83087_3744_1_832 p L r)

private theorem ec83087_3744_1_843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3744_1_25)) (Nat.mul (nat_lit 10) ec83087_3744_1_439) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_768 p L r (nat_lit 10) (ec83087_3744_1_832 p L r)

private theorem ec83087_3744_1_844 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_560 ec83087_3744_1_321 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_560 (Nat.add ec83087_3744_1_302 ec83087_3744_1_321) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_3744_1_560 ec83087_3744_1_302 ec83087_3744_1_321 Bool.true Bool.false ec83087_3744_1_841

private theorem ec83087_3744_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_298 p) ec83087_3744_1_523 → @Eq Real (ec83087_3744_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3744_1_77 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_538 ec83087_3744_1_523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_783 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3744_1_77 p)) (ec83087_3744_1_298 p) ec83087_3744_1_538 ec83087_3744_1_523 (ec83087_3744_1_829 p L)

private theorem ec83087_3744_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 ec83087_3744_1_150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r ec83087_3744_1_150 ec83087_3744_1_32 (ec83087_3744_1_649 p) (ec83087_3744_1_831 p L r)

private theorem ec83087_3744_1_847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_150 (ec83087_3744_1_649 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_150 ec83087_3744_1_32 (ec83087_3744_1_649 p) (ec83087_3744_1_831 p L r)

private theorem ec83087_3744_1_848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) ec83087_3744_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 ec83087_3744_1_150) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r ec83087_3744_1_150 ec83087_3744_1_32 (ec83087_3744_1_649 p) (ec83087_3744_1_831 p L r)

private theorem ec83087_3744_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_640) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_640 Bool.false (nat_lit 6399) (ec83087_3744_1_839 p L r)

private theorem ec83087_3744_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_298 p))) (Nat.mul (nat_lit 65536) ec83087_3744_1_518) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_782 p L (ec83087_3744_1_298 p) ec83087_3744_1_518 (nat_lit 65536) (ec83087_3744_1_835 p L)

private theorem ec83087_3744_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_684) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_684 Bool.false (nat_lit 6399) (ec83087_3744_1_840 p L hL r)

private theorem ec83087_3744_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_88 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_278 (ec83087_3744_1_88 p) (ec83087_3744_1_714 p) (ec83087_3744_1_836 p L)

private theorem ec83087_3744_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_88 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_278) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_278 (ec83087_3744_1_88 p) (ec83087_3744_1_714 p) (ec83087_3744_1_836 p L)

private theorem ec83087_3744_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_278 (ec83087_3744_1_714 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_278 (ec83087_3744_1_88 p) (ec83087_3744_1_714 p) (ec83087_3744_1_836 p L)

private theorem ec83087_3744_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LE.le Real Real.instLE ec83087_3744_1_145 (ec83087_3744_1_124 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_467 ec83087_3744_1_542) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_760 p L r ec83087_3744_1_145 (ec83087_3744_1_124 p r) ec83087_3744_1_467 ec83087_3744_1_542 (ec83087_3744_1_751 p L r ec83087_3744_1_263 ec83087_3744_1_145 (ec83087_3744_1_708 p) (ec83087_3744_1_815 p L r)) (ec83087_3744_1_752 p L r ec83087_3744_1_334 (ec83087_3744_1_124 p r) (ec83087_3744_1_739 p L r) (ec83087_3744_1_799 p L r))

private theorem ec83087_3744_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_467 ec83087_3744_1_542) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_855 p L r (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_3744_1_92 (ec83087_3744_1_72 p r) (ec83087_3744_1_227 p r) ec83087_3744_1_478)

private theorem ec83087_3744_1_857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_305 p) (ec83087_3744_1_280 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_553 ec83087_3744_1_552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_783 p L (ec83087_3744_1_280 p) (ec83087_3744_1_305 p) ec83087_3744_1_553 ec83087_3744_1_552 (ec83087_3744_1_778 p L ec83087_3744_1_341 (ec83087_3744_1_280 p) (ec83087_3744_1_745 p L) (ec83087_3744_1_806 p L)) (ec83087_3744_1_779 p L ec83087_3744_1_336 (ec83087_3744_1_305 p) (ec83087_3744_1_740 p L) (ec83087_3744_1_810 p L))

private theorem ec83087_3744_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_553 ec83087_3744_1_552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_857 p L (ec83087_3744_1_291 p).2

private theorem ec83087_3744_1_859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) ec83087_3744_1_32 ec83087_3744_1_433 → @Eq Real ec83087_3744_1_32 ec83087_3744_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_444 ec83087_3744_1_433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r ec83087_3744_1_66 ec83087_3744_1_32 ec83087_3744_1_444 ec83087_3744_1_433 (ec83087_3744_1_842 p L r)

private theorem ec83087_3744_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_27) ec83087_3744_1_512 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3744_1_67 ec83087_3744_1_27)) (Nat.add ec83087_3744_1_443 ec83087_3744_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_757 p L r ec83087_3744_1_67 ec83087_3744_1_27 ec83087_3744_1_443 ec83087_3744_1_512 (ec83087_3744_1_843 p L r)

private theorem ec83087_3744_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (ec83087_3744_1_344 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 ec83087_3744_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r ec83087_3744_1_140 (ec83087_3744_1_344 p) (ec83087_3744_1_596 p) (ec83087_3744_1_847 p L r)

private theorem ec83087_3744_1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_344 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 ec83087_3744_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r ec83087_3744_1_140 (ec83087_3744_1_344 p) (ec83087_3744_1_596 p) (ec83087_3744_1_847 p L r)

private theorem ec83087_3744_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_140 (ec83087_3744_1_596 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_140 (ec83087_3744_1_344 p) (ec83087_3744_1_596 p) (ec83087_3744_1_847 p L r)

private theorem ec83087_3744_1_864 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_3744_1_560 (Nat.add ec83087_3744_1_302 ec83087_3744_1_321) (Bool.or Bool.true Bool.false) :=
  ec83087_3744_1_844 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_3744_1_560 ec83087_3744_1_306 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_3744_1_560 ec83087_3744_1_26 ec83087_3744_1_371 ec83087_3744_1_155 ec83087_3744_1_217 (ec83087_3744_1_559 ec83087_3744_1_9 ec83087_3744_1_26 ec83087_3744_1_151 ec83087_3744_1_688) (ec83087_3744_1_557 ec83087_3744_1_42 ec83087_3744_1_371 ec83087_3744_1_272 ec83087_3744_1_558) ec83087_3744_1_549))

private theorem ec83087_3744_1_865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_281 p) ec83087_3744_1_104) ec83087_3744_1_631 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_298 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_281 p) ec83087_3744_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_529 ec83087_3744_1_631) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_780 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_298 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_281 p) ec83087_3744_1_104) ec83087_3744_1_529 ec83087_3744_1_631 (ec83087_3744_1_850 p L)

private theorem ec83087_3744_1_866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_670 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_685 ec83087_3744_1_670) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_685 ec83087_3744_1_670 Bool.false Bool.false (ec83087_3744_1_851 p L hL r)

private theorem ec83087_3744_1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_629) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_629 Bool.false (nat_lit 6399) (ec83087_3744_1_856 p L r)

private theorem ec83087_3744_1_868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_3744_1_88 p))) (Nat.mul (nat_lit 300) ec83087_3744_1_511) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_782 p L (ec83087_3744_1_88 p) ec83087_3744_1_511 (nat_lit 300) (ec83087_3744_1_853 p L)

private theorem ec83087_3744_1_869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) ec83087_3744_1_32 ec83087_3744_1_448 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_88 p) ec83087_3744_1_32) (Nat.add ec83087_3744_1_509 ec83087_3744_1_448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_788 p L (ec83087_3744_1_88 p) ec83087_3744_1_32 ec83087_3744_1_509 ec83087_3744_1_448 (ec83087_3744_1_852 p L)

private theorem ec83087_3744_1_870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) ec83087_3744_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 ec83087_3744_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r ec83087_3744_1_87 ec83087_3744_1_277 (ec83087_3744_1_534 p) (ec83087_3744_1_863 p L r)

private theorem ec83087_3744_1_871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_87 (ec83087_3744_1_534 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_87 ec83087_3744_1_277 (ec83087_3744_1_534 p) (ec83087_3744_1_863 p L r)

private theorem ec83087_3744_1_872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_277) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 ec83087_3744_1_87) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r ec83087_3744_1_87 ec83087_3744_1_277 (ec83087_3744_1_534 p) (ec83087_3744_1_863 p L r)

private theorem ec83087_3744_1_873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_269 (ec83087_3744_1_705 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_269 (ec83087_3744_1_299 p) (ec83087_3744_1_705 p) (ec83087_3744_1_854 p L)

private theorem ec83087_3744_1_874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_299 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_269 (ec83087_3744_1_299 p) (ec83087_3744_1_705 p) (ec83087_3744_1_854 p L)

private theorem ec83087_3744_1_875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_269) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_269 (ec83087_3744_1_299 p) (ec83087_3744_1_705 p) (ec83087_3744_1_854 p L)

private theorem ec83087_3744_1_876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 1030792151039999999)) ec83087_3744_1_652) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_652 Bool.false (nat_lit 1030792151039999999) (ec83087_3744_1_858 p L)

private theorem ec83087_3744_1_877 :
    @LT.lt Real Real.instLT ec83087_3744_1_101 ec83087_3744_1_384 :=
  ec83087_3744_1_141 ec83087_3744_1_531 (Nat.add ec83087_3744_1_302 ec83087_3744_1_321) ec83087_3744_1_101 ec83087_3744_1_384 (Nat.mul (nat_lit 5865) ec83087_3744_1_125) (Nat.mul (nat_lit 256) ec83087_3744_1_201) (ec83087_3744_1_562 ec83087_3744_1_59 ec83087_3744_1_125 (nat_lit 5865) (ec83087_3744_1_557 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_3744_1_715)) (ec83087_3744_1_564 ec83087_3744_1_371 ec83087_3744_1_201 (nat_lit 256) (ec83087_3744_1_559 ec83087_3744_1_42 ec83087_3744_1_371 ec83087_3744_1_272 ec83087_3744_1_558)) (nat_lit 0) ((by decide +kernel)) ec83087_3744_1_864

private theorem ec83087_3744_1_878 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_36 (ec83087_3744_1_452 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_36 ec83087_3744_1_109 (ec83087_3744_1_452 p) (ec83087_3744_1_871 p L r)

private theorem ec83087_3744_1_879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) ec83087_3744_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 ec83087_3744_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r ec83087_3744_1_36 ec83087_3744_1_109 (ec83087_3744_1_452 p) (ec83087_3744_1_871 p L r)

private theorem ec83087_3744_1_880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 ec83087_3744_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r ec83087_3744_1_36 ec83087_3744_1_109 (ec83087_3744_1_452 p) (ec83087_3744_1_871 p L r)

private theorem ec83087_3744_1_881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3744_1_277)) (Nat.mul (nat_lit 594) ec83087_3744_1_401) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_759 p L r ec83087_3744_1_277 ec83087_3744_1_401 (nat_lit 594) (ec83087_3744_1_872 p L r)

private theorem ec83087_3744_1_882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3744_1_277) (Nat.mul (nat_lit 100) ec83087_3744_1_402) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_769 p L r (nat_lit 100) (ec83087_3744_1_870 p L r)

private theorem ec83087_3744_1_883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec83087_3744_1_277) (Nat.mul (nat_lit 1) ec83087_3744_1_402) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_769 p L r (nat_lit 1) (ec83087_3744_1_870 p L r)

private theorem ec83087_3744_1_884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_656 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_636 ec83087_3744_1_656) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_636 ec83087_3744_1_656 Bool.false Bool.false (ec83087_3744_1_867 p L r)

private theorem ec83087_3744_1_885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) ec83087_3744_1_25 ec83087_3744_1_442 → @Eq Real ec83087_3744_1_25 ec83087_3744_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_401 ec83087_3744_1_442) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r ec83087_3744_1_277 ec83087_3744_1_25 ec83087_3744_1_401 ec83087_3744_1_442 (ec83087_3744_1_872 p L r)

private theorem ec83087_3744_1_886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_299 p) ec83087_3744_1_504 → @Eq Real (ec83087_3744_1_299 p) (ec83087_3744_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_517 ec83087_3744_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_783 p L (ec83087_3744_1_130 p) (ec83087_3744_1_299 p) ec83087_3744_1_517 ec83087_3744_1_504 (ec83087_3744_1_868 p L)

private theorem ec83087_3744_1_887 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_299 p))) (Nat.mul (nat_lit 65536) ec83087_3744_1_506) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_782 p L (ec83087_3744_1_299 p) ec83087_3744_1_506 (nat_lit 65536) (ec83087_3744_1_875 p L)

private theorem ec83087_3744_1_888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_274 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_252 (ec83087_3744_1_274 p) (ec83087_3744_1_687 p) (ec83087_3744_1_873 p L)

private theorem ec83087_3744_1_889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_252 (ec83087_3744_1_687 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_252 (ec83087_3744_1_274 p) (ec83087_3744_1_687 p) (ec83087_3744_1_873 p L)

private theorem ec83087_3744_1_890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_252) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_252 (ec83087_3744_1_274 p) (ec83087_3744_1_687 p) (ec83087_3744_1_873 p L)

private theorem ec83087_3744_1_891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_660 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_654 ec83087_3744_1_660) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_654 ec83087_3744_1_660 Bool.false Bool.false (ec83087_3744_1_876 p L)

private theorem ec83087_3744_1_892 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_566 p) (Nat.add ec83087_3744_1_220 ec83087_3744_1_235) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3744_1_566 p) ec83087_3744_1_101 ec83087_3744_1_384 ec83087_3744_1_220 ec83087_3744_1_235 (ec83087_3744_1_572 p ec83087_3744_1_59 ec83087_3744_1_155 (nat_lit 5865) (ec83087_3744_1_570 p ec83087_3744_1_9 ec83087_3744_1_59 (ec83087_3744_1_192 p) (ec83087_3744_1_691 p))) (ec83087_3744_1_573 p ec83087_3744_1_371 ec83087_3744_1_217 (nat_lit 256) (ec83087_3744_1_571 p ec83087_3744_1_42 ec83087_3744_1_371 (ec83087_3744_1_292 p) (ec83087_3744_1_567 p))) ec83087_3744_1_877

private theorem ec83087_3744_1_893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_357 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 ec83087_3744_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r ec83087_3744_1_0 (ec83087_3744_1_357 p) ec83087_3744_1_177 (ec83087_3744_1_878 p L r)

private theorem ec83087_3744_1_894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (ec83087_3744_1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 ec83087_3744_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r ec83087_3744_1_0 (ec83087_3744_1_357 p) ec83087_3744_1_177 (ec83087_3744_1_878 p L r)

private theorem ec83087_3744_1_895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) ec83087_3744_1_0 ec83087_3744_1_177 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_750 p L r ec83087_3744_1_0 (ec83087_3744_1_357 p) ec83087_3744_1_177 (ec83087_3744_1_878 p L r)

private theorem ec83087_3744_1_896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_566 p) ec83087_3744_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_566 p) (Nat.add ec83087_3744_1_325 ec83087_3744_1_311) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3744_1_566 p) ec83087_3744_1_325 ec83087_3744_1_311 Bool.true Bool.false (ec83087_3744_1_892 p)

private theorem ec83087_3744_1_897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) ec83087_3744_1_145 ec83087_3744_1_473 → @Eq Real ec83087_3744_1_145 ec83087_3744_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_390 ec83087_3744_1_473) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r ec83087_3744_1_109 ec83087_3744_1_145 ec83087_3744_1_390 ec83087_3744_1_473 (ec83087_3744_1_880 p L r)

private theorem ec83087_3744_1_898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) ec83087_3744_1_70 ec83087_3744_1_535 → @LE.le Real Real.instLE ec83087_3744_1_283 ec83087_3744_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_413 ec83087_3744_1_535) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_760 p L r ec83087_3744_1_283 ec83087_3744_1_70 ec83087_3744_1_413 ec83087_3744_1_535 (ec83087_3744_1_881 p L r)

private theorem ec83087_3744_1_899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real ec83087_3744_1_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add (nat_lit 0) ec83087_3744_1_393) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_109 (nat_lit 0) ec83087_3744_1_393 (ec83087_3744_1_754 p L r) (ec83087_3744_1_879 p L r)

private theorem ec83087_3744_1_900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add (nat_lit 0) ec83087_3744_1_393) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_899 p L r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec83087_3744_1_901 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) ec83087_3744_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_354 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_752 p L r (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2470228)) (ec83087_3744_1_895 p L r)

private theorem ec83087_3744_1_902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_354 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_751 p L r (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2470228)) (ec83087_3744_1_895 p L r)

private theorem ec83087_3744_1_903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_280 p) ec83087_3744_1_104) ec83087_3744_1_626 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_280 p) ec83087_3744_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_510 ec83087_3744_1_626) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_780 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_280 p) ec83087_3744_1_104) ec83087_3744_1_510 ec83087_3744_1_626 (ec83087_3744_1_887 p L)

private theorem ec83087_3744_1_904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_3744_1_29 p)) ec83087_3744_1_428 → @Eq Real (ec83087_3744_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_3744_1_29 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_494 ec83087_3744_1_428) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_786 p L (ec83087_3744_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_3744_1_29 p)) ec83087_3744_1_494 ec83087_3744_1_428 (ec83087_3744_1_888 p L)

private theorem ec83087_3744_1_905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_236 (ec83087_3744_1_671 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_236 (ec83087_3744_1_273 p) (ec83087_3744_1_671 p) (ec83087_3744_1_889 p L)

private theorem ec83087_3744_1_906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_273 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_236 (ec83087_3744_1_273 p) (ec83087_3744_1_671 p) (ec83087_3744_1_889 p L)

private theorem ec83087_3744_1_907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_273 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_236 (ec83087_3744_1_273 p) (ec83087_3744_1_671 p) (ec83087_3744_1_889 p L)

private theorem ec83087_3744_1_908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (ec83087_3744_1_351 p) ec83087_3744_1_412 → @Eq Real (ec83087_3744_1_357 p) (ec83087_3744_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_376 ec83087_3744_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_753 p L r (ec83087_3744_1_357 p) (ec83087_3744_1_351 p) ec83087_3744_1_376 ec83087_3744_1_412 (ec83087_3744_1_893 p L r)

private theorem ec83087_3744_1_909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_400) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_400 Bool.false (nat_lit 6399) (ec83087_3744_1_900 p L r)

private theorem ec83087_3744_1_910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_3744_1_59)) (Nat.mul (nat_lit 69) ec83087_3744_1_367) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_759 p L r ec83087_3744_1_59 ec83087_3744_1_367 (nat_lit 69) (ec83087_3744_1_902 p L r)

private theorem ec83087_3744_1_911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_22 L) ec83087_3744_1_548 → @LE.le Real Real.instLE (ec83087_3744_1_273 p) (ec83087_3744_1_22 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_468 ec83087_3744_1_548) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_784 p L (ec83087_3744_1_273 p) (ec83087_3744_1_22 L) ec83087_3744_1_468 ec83087_3744_1_548 (ec83087_3744_1_906 p L)

private theorem ec83087_3744_1_912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_212 ec83087_3744_1_25 (ec83087_3744_1_659 p) (ec83087_3744_1_905 p L)

private theorem ec83087_3744_1_913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) ec83087_3744_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_212 ec83087_3744_1_25 (ec83087_3744_1_659 p) (ec83087_3744_1_905 p L)

private theorem ec83087_3744_1_914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_212 (ec83087_3744_1_659 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_212 ec83087_3744_1_25 (ec83087_3744_1_659 p) (ec83087_3744_1_905 p L)

private theorem ec83087_3744_1_915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add (nat_lit 0) ec83087_3744_1_363) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_756 p L r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 (nat_lit 0) ec83087_3744_1_363 (ec83087_3744_1_754 p L r) (ec83087_3744_1_901 p L r)

private theorem ec83087_3744_1_916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add (nat_lit 0) ec83087_3744_1_363) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_915 p L r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec83087_3744_1_917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) ec83087_3744_1_289 ec83087_3744_1_421 → @LT.lt Real Real.instLT ec83087_3744_1_91 ec83087_3744_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_372 ec83087_3744_1_421) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_756 p L r ec83087_3744_1_91 ec83087_3744_1_289 ec83087_3744_1_372 ec83087_3744_1_421 (ec83087_3744_1_910 p L r)

private theorem ec83087_3744_1_918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_577 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_426 ec83087_3744_1_577) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_426 ec83087_3744_1_577 Bool.false Bool.true (ec83087_3744_1_909 p L r)

private theorem ec83087_3744_1_919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 155456)) ec83087_3744_1_373) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_373 Bool.true (nat_lit 155456) (ec83087_3744_1_916 p L r)

private theorem ec83087_3744_1_920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_566 p) (Nat.add ec83087_3744_1_325 ec83087_3744_1_311) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_896 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_3744_1_566 p) ec83087_3744_1_295 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3744_1_566 p) ec83087_3744_1_371 (ec83087_3744_1_88 p) ec83087_3744_1_201 ec83087_3744_1_125 (ec83087_3744_1_570 p ec83087_3744_1_42 ec83087_3744_1_371 (ec83087_3744_1_292 p) (ec83087_3744_1_567 p)) (ec83087_3744_1_571 p (nat_lit 1) (ec83087_3744_1_88 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_3744_1_722 p)) (ec83087_3744_1_797 p)))

private theorem ec83087_3744_1_921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_22 L) (ec83087_3744_1_357 p)) (Nat.add ec83087_3744_1_545 ec83087_3744_1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_758 p L r (ec83087_3744_1_22 L) (ec83087_3744_1_357 p) ec83087_3744_1_545 ec83087_3744_1_374 (ec83087_3744_1_752 p L r ec83087_3744_1_349 (ec83087_3744_1_22 L) (ec83087_3744_1_743 p L r) (ec83087_3744_1_749 p L r)) (ec83087_3744_1_894 p L r)

private theorem ec83087_3744_1_922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec83087_3744_1_25) (Nat.mul (nat_lit 3) ec83087_3744_1_458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_781 p L ec83087_3744_1_25 ec83087_3744_1_458 (nat_lit 3) (ec83087_3744_1_913 p L)

private theorem ec83087_3744_1_923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) ec83087_3744_1_277 ec83087_3744_1_427 → @Eq Real ec83087_3744_1_25 ec83087_3744_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_460 ec83087_3744_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_786 p L ec83087_3744_1_25 ec83087_3744_1_277 ec83087_3744_1_460 ec83087_3744_1_427 (ec83087_3744_1_912 p L)

private theorem ec83087_3744_1_924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) ec83087_3744_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_180 ec83087_3744_1_32 (ec83087_3744_1_647 p) (ec83087_3744_1_914 p L)

private theorem ec83087_3744_1_925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_180 (ec83087_3744_1_647 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_180 ec83087_3744_1_32 (ec83087_3744_1_647 p) (ec83087_3744_1_914 p L)

private theorem ec83087_3744_1_926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_180 ec83087_3744_1_32 (ec83087_3744_1_647 p) (ec83087_3744_1_914 p L)

private theorem ec83087_3744_1_927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3744_1_305 p) (ec83087_3744_1_77 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_551 ec83087_3744_1_527) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_784 p L (ec83087_3744_1_305 p) (ec83087_3744_1_77 p) ec83087_3744_1_551 ec83087_3744_1_527 (ec83087_3744_1_778 p L ec83087_3744_1_336 (ec83087_3744_1_305 p) (ec83087_3744_1_740 p L) (ec83087_3744_1_810 p L)) (ec83087_3744_1_821 p L)

private theorem ec83087_3744_1_928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_551 ec83087_3744_1_527) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_927 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3744_1_286 p) (ec83087_3744_1_37 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_3744_1_291 p).1)

private theorem ec83087_3744_1_929 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) ec83087_3744_1_66 ec83087_3744_1_471 → @Eq Real ec83087_3744_1_32 ec83087_3744_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_446 ec83087_3744_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_786 p L ec83087_3744_1_32 ec83087_3744_1_66 ec83087_3744_1_446 ec83087_3744_1_471 (ec83087_3744_1_926 p L)

private theorem ec83087_3744_1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_344 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_127 (ec83087_3744_1_344 p) (ec83087_3744_1_584 p) (ec83087_3744_1_925 p L)

private theorem ec83087_3744_1_931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_127 (ec83087_3744_1_584 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_127 (ec83087_3744_1_344 p) (ec83087_3744_1_584 p) (ec83087_3744_1_925 p L)

private theorem ec83087_3744_1_932 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_344 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_127) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_127 (ec83087_3744_1_344 p) (ec83087_3744_1_584 p) (ec83087_3744_1_925 p L)

private theorem ec83087_3744_1_933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_3744_1_101 (ec83087_3744_1_121 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_141 (ec83087_3744_1_543 p) (Nat.add ec83087_3744_1_325 ec83087_3744_1_311) ec83087_3744_1_101 (ec83087_3744_1_121 p) (Nat.mul (nat_lit 5865) ec83087_3744_1_166) (Nat.mul (nat_lit 256) ec83087_3744_1_131) (ec83087_3744_1_573 p ec83087_3744_1_59 ec83087_3744_1_166 (nat_lit 5865) (ec83087_3744_1_571 p ec83087_3744_1_9 ec83087_3744_1_59 (ec83087_3744_1_192 p) (ec83087_3744_1_691 p))) (ec83087_3744_1_572 p (ec83087_3744_1_88 p) ec83087_3744_1_131 (nat_lit 256) (ec83087_3744_1_570 p (nat_lit 1) (ec83087_3744_1_88 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_3744_1_722 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_3744_1_920 p)

private theorem ec83087_3744_1_934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 1030792151039999999)) ec83087_3744_1_645) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_645 Bool.false (nat_lit 1030792151039999999) (ec83087_3744_1_928 p L)

private theorem ec83087_3744_1_935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3744_1_67 ec83087_3744_1_27)) (Nat.add ec83087_3744_1_443 ec83087_3744_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_860 p L r (ec83087_3744_1_751 p L r ec83087_3744_1_309 ec83087_3744_1_27 (ec83087_3744_1_729 p L) (ec83087_3744_1_808 p L r))

private theorem ec83087_3744_1_936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_344 p))) ec83087_3744_1_440 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_3744_1_775 p L) (ec83087_3744_1_344 p) ec83087_3744_1_440 (ec83087_3744_1_930 p L)

private theorem ec83087_3744_1_937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) ec83087_3744_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_85 ec83087_3744_1_277 (ec83087_3744_1_514 p) (ec83087_3744_1_931 p L)

private theorem ec83087_3744_1_938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_277) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_85 ec83087_3744_1_277 (ec83087_3744_1_514 p) (ec83087_3744_1_931 p L)

private theorem ec83087_3744_1_939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_85 (ec83087_3744_1_514 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_85 ec83087_3744_1_277 (ec83087_3744_1_514 p) (ec83087_3744_1_931 p L)

private theorem ec83087_3744_1_940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real ec83087_3744_1_371 ec83087_3744_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_490 ec83087_3744_1_447) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r ec83087_3744_1_26 ec83087_3744_1_371 ec83087_3744_1_490 ec83087_3744_1_447 (ec83087_3744_1_751 p L r ec83087_3744_1_276 ec83087_3744_1_26 (ec83087_3744_1_713 p) (ec83087_3744_1_813 p L r)) (ec83087_3744_1_826 p L r)

private theorem ec83087_3744_1_941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_519 p) (Nat.add ec83087_3744_1_175 ec83087_3744_1_219) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_3744_1_519 p) ec83087_3744_1_101 (ec83087_3744_1_121 p) ec83087_3744_1_175 ec83087_3744_1_219 (ec83087_3744_1_525 p ec83087_3744_1_59 ec83087_3744_1_116 (nat_lit 5865) (ec83087_3744_1_520 p (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_3744_1_709 p))) (ec83087_3744_1_526 p (ec83087_3744_1_88 p) ec83087_3744_1_171 (nat_lit 256) (ec83087_3744_1_516 p ec83087_3744_1_6 (ec83087_3744_1_88 p) ec83087_3744_1_164 (ec83087_3744_1_675 p))) (ec83087_3744_1_933 p)

private theorem ec83087_3744_1_942 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_490 ec83087_3744_1_447) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_940 p L r ec83087_3744_1_549

private theorem ec83087_3744_1_943 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_188 p) ec83087_3744_1_621 → @Eq Real (ec83087_3744_1_344 p) (ec83087_3744_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_437 ec83087_3744_1_621) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_786 p L (ec83087_3744_1_344 p) (ec83087_3744_1_188 p) ec83087_3744_1_437 ec83087_3744_1_621 (ec83087_3744_1_932 p L)

private theorem ec83087_3744_1_944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_519 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_3744_1_304) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_524 p ec83087_3744_1_304 Bool.true (nat_lit 299) (ec83087_3744_1_941 p)

private theorem ec83087_3744_1_945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_519 p) ec83087_3744_1_328 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_519 p) (Nat.add ec83087_3744_1_319 ec83087_3744_1_328) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_3744_1_519 p) ec83087_3744_1_319 ec83087_3744_1_328 Bool.true Bool.false (ec83087_3744_1_944 p)

private theorem ec83087_3744_1_946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) ec83087_3744_1_26 ec83087_3744_1_493 → @Eq Real ec83087_3744_1_26 ec83087_3744_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_622 ec83087_3744_1_493) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r ec83087_3744_1_173 ec83087_3744_1_26 ec83087_3744_1_622 ec83087_3744_1_493 (ec83087_3744_1_935 p L r)

private theorem ec83087_3744_1_947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LE.le Real Real.instLE ec83087_3744_1_283 ec83087_3744_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_413 ec83087_3744_1_535) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_898 p L r (ec83087_3744_1_762 p L r ec83087_3744_1_28 ec83087_3744_1_532 (nat_lit 256) (ec83087_3744_1_752 p L r ec83087_3744_1_323 ec83087_3744_1_28 (ec83087_3744_1_737 p L r) (ec83087_3744_1_803 p L r)))

private theorem ec83087_3744_1_948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_413 ec83087_3744_1_535) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_947 p L r ec83087_3744_1_193

private theorem ec83087_3744_1_949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_718 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_648 ec83087_3744_1_718) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_648 ec83087_3744_1_718 Bool.false Bool.true (ec83087_3744_1_934 p L)

private theorem ec83087_3744_1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_615) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_615 Bool.false (nat_lit 6399) (ec83087_3744_1_942 p L r)

private theorem ec83087_3744_1_951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_29 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_47 (ec83087_3744_1_29 p) (ec83087_3744_1_451 p) (ec83087_3744_1_939 p L)

private theorem ec83087_3744_1_952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_29 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_47 (ec83087_3744_1_29 p) (ec83087_3744_1_451 p) (ec83087_3744_1_939 p L)

private theorem ec83087_3744_1_953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_47 (ec83087_3744_1_451 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_47 (ec83087_3744_1_29 p) (ec83087_3744_1_451 p) (ec83087_3744_1_939 p L)

private theorem ec83087_3744_1_954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_3744_1_277)) (Nat.mul (nat_lit 100) ec83087_3744_1_432) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_782 p L ec83087_3744_1_277 ec83087_3744_1_432 (nat_lit 100) (ec83087_3744_1_938 p L)

private theorem ec83087_3744_1_955 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_357 p) ec83087_3744_1_395 → @Eq Real (ec83087_3744_1_357 p) (ec83087_3744_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_440 ec83087_3744_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_783 p L (ec83087_3744_1_351 p) (ec83087_3744_1_357 p) ec83087_3744_1_440 ec83087_3744_1_395 (ec83087_3744_1_936 p L)

private theorem ec83087_3744_1_956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_519 p) (Nat.add ec83087_3744_1_319 ec83087_3744_1_328) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_945 p (ec83087_3744_1_524 p ec83087_3744_1_315 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3744_1_519 p) (ec83087_3744_1_130 p) (ec83087_3744_1_299 p) ec83087_3744_1_207 ec83087_3744_1_214 (ec83087_3744_1_525 p (ec83087_3744_1_88 p) ec83087_3744_1_169 (nat_lit 300) (ec83087_3744_1_520 p ec83087_3744_1_6 (ec83087_3744_1_88 p) ec83087_3744_1_164 (ec83087_3744_1_675 p))) (ec83087_3744_1_516 p ec83087_3744_1_50 (ec83087_3744_1_299 p) (ec83087_3744_1_293 p) (ec83087_3744_1_515 p)) (ec83087_3744_1_247 p)))

private theorem ec83087_3744_1_957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 249)) ec83087_3744_1_620) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_620 Bool.false (nat_lit 249) (ec83087_3744_1_948 p L r)

private theorem ec83087_3744_1_958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3744_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 ec83087_3744_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L ec83087_3744_1_14 ec83087_3744_1_59 (ec83087_3744_1_391 p) (ec83087_3744_1_953 p L)

private theorem ec83087_3744_1_959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) ec83087_3744_1_14 (ec83087_3744_1_391 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_776 p L ec83087_3744_1_14 ec83087_3744_1_59 (ec83087_3744_1_391 p) (ec83087_3744_1_953 p L)

private theorem ec83087_3744_1_960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) ec83087_3744_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 ec83087_3744_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L ec83087_3744_1_14 ec83087_3744_1_59 (ec83087_3744_1_391 p) (ec83087_3744_1_953 p L)

private theorem ec83087_3744_1_961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3744_1_29 p))) (Nat.mul (nat_lit 100) ec83087_3744_1_417) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_782 p L (ec83087_3744_1_29 p) ec83087_3744_1_417 (nat_lit 100) (ec83087_3744_1_951 p L)

private theorem ec83087_3744_1_962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_3744_1_29 p)) (Nat.mul (nat_lit 20) ec83087_3744_1_415) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_781 p L (ec83087_3744_1_29 p) ec83087_3744_1_415 (nat_lit 20) (ec83087_3744_1_952 p L)

private theorem ec83087_3744_1_963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LE.le Real Real.instLE ec83087_3744_1_371 (ec83087_3744_1_88 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_445 ec83087_3744_1_462) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_830 p L r (ec83087_3744_1_752 p L r ec83087_3744_1_255 (ec83087_3744_1_88 p) (ec83087_3744_1_695 p) (ec83087_3744_1_816 p L r))

private theorem ec83087_3744_1_964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) ec83087_3744_1_96 ec83087_3744_1_420 → @LT.lt Real Real.instLT ec83087_3744_1_289 ec83087_3744_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_438 ec83087_3744_1_420) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_780 p L ec83087_3744_1_289 ec83087_3744_1_96 ec83087_3744_1_438 ec83087_3744_1_420 (ec83087_3744_1_954 p L)

private theorem ec83087_3744_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_3744_1_98 (ec83087_3744_1_312 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_3744_1_74 (ec83087_3744_1_464 p) (Nat.add ec83087_3744_1_319 ec83087_3744_1_328) ec83087_3744_1_98 (ec83087_3744_1_312 p) (Nat.mul (nat_lit 439875) ec83087_3744_1_138) (Nat.mul (nat_lit 64) ec83087_3744_1_222) (ec83087_3744_1_526 p ec83087_3744_1_59 ec83087_3744_1_138 (nat_lit 439875) (ec83087_3744_1_516 p (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_3744_1_709 p))) (ec83087_3744_1_525 p (ec83087_3744_1_299 p) ec83087_3744_1_222 (nat_lit 64) (ec83087_3744_1_520 p ec83087_3744_1_50 (ec83087_3744_1_299 p) (ec83087_3744_1_293 p) (ec83087_3744_1_515 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_3744_1_956 p)

private theorem ec83087_3744_1_966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_612 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_623 ec83087_3744_1_612) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_623 ec83087_3744_1_612 Bool.false Bool.false (ec83087_3744_1_957 p L r)

private theorem ec83087_3744_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_357 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_375 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_778 p L (nat_lit 1) (ec83087_3744_1_357 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76059036013693764028385134178610708480)) (ec83087_3744_1_959 p L)

private theorem ec83087_3744_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L)) (ec83087_3744_1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_375 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_779 p L (nat_lit 1) (ec83087_3744_1_357 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76059036013693764028385134178610708480)) (ec83087_3744_1_959 p L)

private theorem ec83087_3744_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_3744_1_59) (Nat.mul (nat_lit 70) ec83087_3744_1_399) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_789 p L (nat_lit 70) (ec83087_3744_1_960 p L)

private theorem ec83087_3744_1_970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_3744_1_59) (Nat.mul (nat_lit 1048576) ec83087_3744_1_399) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_789 p L (nat_lit 1048576) (ec83087_3744_1_960 p L)

private theorem ec83087_3744_1_971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_3744_1_59)) (Nat.mul (nat_lit 18446744073709551616) ec83087_3744_1_398) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_782 p L ec83087_3744_1_59 ec83087_3744_1_398 (nat_lit 18446744073709551616) (ec83087_3744_1_958 p L)

private theorem ec83087_3744_1_972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_273 p) ec83087_3744_1_466 → @Eq Real (ec83087_3744_1_273 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3744_1_29 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_430 ec83087_3744_1_466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_783 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3744_1_29 p)) (ec83087_3744_1_273 p) ec83087_3744_1_430 ec83087_3744_1_466 (ec83087_3744_1_961 p L)

private theorem ec83087_3744_1_973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_408 p L) ec83087_3744_1_290) (Nat.add ec83087_3744_1_507 ec83087_3744_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_758 p L r (ec83087_3744_1_408 p L) ec83087_3744_1_290 ec83087_3744_1_507 ec83087_3744_1_414 (ec83087_3744_1_752 p L r ec83087_3744_1_288 (ec83087_3744_1_408 p L) (ec83087_3744_1_721 p) (ec83087_3744_1_811 p L r)) (ec83087_3744_1_883 p L r)

private theorem ec83087_3744_1_974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.add ec83087_3744_1_203 ec83087_3744_1_265) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_593 p ec83087_3744_1_98 (ec83087_3744_1_312 p) ec83087_3744_1_203 ec83087_3744_1_265 (ec83087_3744_1_595 p ec83087_3744_1_59 ec83087_3744_1_160 (nat_lit 439875) (ec83087_3744_1_587 p (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_3744_1_742 p))) (ec83087_3744_1_598 p (ec83087_3744_1_299 p) ec83087_3744_1_249 (nat_lit 64) (ec83087_3744_1_588 p ec83087_3744_1_76 (ec83087_3744_1_299 p) ec83087_3744_1_449 (ec83087_3744_1_591 p))) (ec83087_3744_1_965 p)

private theorem ec83087_3744_1_975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_88 p) ec83087_3744_1_32)) (Nat.add ec83087_3744_1_461 ec83087_3744_1_431) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_824 p L r (ec83087_3744_1_846 p L r)

private theorem ec83087_3744_1_976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add (nat_lit 0) ec83087_3744_1_399) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_780 p L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 (nat_lit 0) ec83087_3744_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_3744_1_775 p L)) (ec83087_3744_1_960 p L)

private theorem ec83087_3744_1_977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add (nat_lit 0) ec83087_3744_1_399) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_976 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec83087_3744_1_978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_3744_1_345) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_599 p ec83087_3744_1_345 Bool.true (nat_lit 9) (ec83087_3744_1_974 p)

private theorem ec83087_3744_1_979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_445 ec83087_3744_1_462) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_963 p L r (ec83087_3744_1_797 p)

private theorem ec83087_3744_1_980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_280 p) ec83087_3744_1_554 → @LT.lt Real Real.instLT ec83087_3744_1_100 (ec83087_3744_1_280 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_418 ec83087_3744_1_554) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_780 p L ec83087_3744_1_100 (ec83087_3744_1_280 p) ec83087_3744_1_418 ec83087_3744_1_554 (ec83087_3744_1_971 p L)

private theorem ec83087_3744_1_981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) ec83087_3744_1_246 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.add ec83087_3744_1_359 ec83087_3744_1_246) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_597 p ec83087_3744_1_359 ec83087_3744_1_246 Bool.true Bool.true (ec83087_3744_1_978 p)

private theorem ec83087_3744_1_982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_654 ec83087_3744_1_660) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_891 p L (ec83087_3744_1_787 p L ec83087_3744_1_658 Bool.false (nat_lit 1572863999) (ec83087_3744_1_783 p L (ec83087_3744_1_281 p) (ec83087_3744_1_301 p) ec83087_3744_1_565 ec83087_3744_1_561 (ec83087_3744_1_778 p L ec83087_3744_1_368 (ec83087_3744_1_281 p) (ec83087_3744_1_771 p L) (ec83087_3744_1_777 p L)) (ec83087_3744_1_779 p L ec83087_3744_1_355 (ec83087_3744_1_301 p) (ec83087_3744_1_764 p L) (ec83087_3744_1_802 p L)) (ec83087_3744_1_282 p).2))

private theorem ec83087_3744_1_983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_748 p L r) (ec83087_3744_1_344 p) ec83087_3744_1_422 → @Eq Real (ec83087_3744_1_344 p) (ec83087_3744_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_603 ec83087_3744_1_422) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_755 p L r (ec83087_3744_1_188 p) (ec83087_3744_1_344 p) ec83087_3744_1_603 ec83087_3744_1_422 (ec83087_3744_1_975 p L r)

private theorem ec83087_3744_1_984 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_609) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_609 Bool.false (nat_lit 6399) (ec83087_3744_1_979 p L r)

private theorem ec83087_3744_1_985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19014759003423441004002154739446448127)) ec83087_3744_1_424) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_424 Bool.true (nat_lit 19014759003423441004002154739446448127) (ec83087_3744_1_977 p L)

private theorem ec83087_3744_1_986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_298 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_3744_1_77 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_538 ec83087_3744_1_523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_845 p L (ec83087_3744_1_837 p L)

private theorem ec83087_3744_1_987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_538 ec83087_3744_1_523) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_986 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_3744_1_37 p) ec83087_3744_1_35 ((by decide +kernel))).2.2.1

private theorem ec83087_3744_1_988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.add ec83087_3744_1_359 ec83087_3744_1_246) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_981 p (ec83087_3744_1_599 p ec83087_3744_1_208 Bool.true (nat_lit 4370077) (ec83087_3744_1_593 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_59 (nat_lit 0) ec83087_3744_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_3744_1_589 p)) (ec83087_3744_1_765 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec83087_3744_1_989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real ec83087_3744_1_145 ec83087_3744_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_390 ec83087_3744_1_473) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_897 p L r (ec83087_3744_1_752 p L r ec83087_3744_1_263 ec83087_3744_1_145 (ec83087_3744_1_708 p) (ec83087_3744_1_815 p L r))

private theorem ec83087_3744_1_990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_390 ec83087_3744_1_473) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_989 p L r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false ec83087_3744_1_92 ec83087_3744_1_59 ec83087_3744_1_297)

private theorem ec83087_3744_1_991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3744_1_273 p) (ec83087_3744_1_22 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_468 ec83087_3744_1_548) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_911 p L (ec83087_3744_1_779 p L ec83087_3744_1_322 (ec83087_3744_1_22 L) (ec83087_3744_1_738 p L) (ec83087_3744_1_812 p L))

private theorem ec83087_3744_1_992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 103079215103999)) ec83087_3744_1_641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_641 Bool.false (nat_lit 103079215103999) (ec83087_3744_1_987 p L)

private theorem ec83087_3744_1_993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_468 ec83087_3744_1_548) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_991 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3744_1_267 p) L hL (ec83087_3744_1_536 p))

private theorem ec83087_3744_1_994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_594) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_594 Bool.false (nat_lit 6399) (ec83087_3744_1_990 p L r)

private theorem ec83087_3744_1_995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3744_1_408 p L) (ec83087_3744_1_274 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_539 ec83087_3744_1_484) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_820 p L (ec83087_3744_1_890 p L)

private theorem ec83087_3744_1_996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_251 p L r)) (ec83087_3744_1_358 ec83087_3744_1_317) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2470228) ec83087_3744_1_354 (Nat.add (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) (Nat.mul (Nat.succ n) (Nat.add (ec83087_3744_1_358 ec83087_3744_1_317) (Nat.add ec83087_3744_1_507 ec83087_3744_1_414))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) Bool.true → @LT.lt Real Real.instLT (ec83087_3744_1_544 p L) (ec83087_3744_1_251 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r) (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) (ec83087_3744_1_544 p L) (ec83087_3744_1_251 p L r) (Nat.add ec83087_3744_1_507 ec83087_3744_1_414) (ec83087_3744_1_358 ec83087_3744_1_317) (ec83087_3744_1_973 p L r)

private theorem ec83087_3744_1_997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real ec83087_3744_1_32 ec83087_3744_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_444 ec83087_3744_1_433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_859 p L r (ec83087_3744_1_848 p L r)

private theorem ec83087_3744_1_998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_444 ec83087_3744_1_433) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_997 p L r ec83087_3744_1_97

private theorem ec83087_3744_1_999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_3744_1_301 p) (ec83087_3744_1_29 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_563 ec83087_3744_1_415) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_784 p L (ec83087_3744_1_301 p) (ec83087_3744_1_29 p) ec83087_3744_1_563 ec83087_3744_1_415 (ec83087_3744_1_778 p L ec83087_3744_1_355 (ec83087_3744_1_301 p) (ec83087_3744_1_764 p L) (ec83087_3744_1_802 p L)) (ec83087_3744_1_952 p L)

private theorem ec83087_3744_1_1000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_563 ec83087_3744_1_415) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_999 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_3744_1_284 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_3744_1_24 p) (ec83087_3744_1_296 p))

private theorem ec83087_3744_1_1001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_281 p) ec83087_3744_1_104) (Nat.add ec83087_3744_1_568 ec83087_3744_1_411) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_788 p L (ec83087_3744_1_281 p) ec83087_3744_1_104 ec83087_3744_1_568 ec83087_3744_1_411 (ec83087_3744_1_779 p L ec83087_3744_1_368 (ec83087_3744_1_281 p) (ec83087_3744_1_771 p L) (ec83087_3744_1_777 p L)) (ec83087_3744_1_970 p L)

private theorem ec83087_3744_1_1002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_397 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_602 ec83087_3744_1_397) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_602 ec83087_3744_1_397 Bool.false Bool.true (ec83087_3744_1_994 p L r)

private theorem ec83087_3744_1_1003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real (ec83087_3744_1_408 p L) (ec83087_3744_1_385 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_502 ec83087_3744_1_616) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_753 p L r (ec83087_3744_1_408 p L) (ec83087_3744_1_385 p L) ec83087_3744_1_502 ec83087_3744_1_616 (ec83087_3744_1_751 p L r ec83087_3744_1_288 (ec83087_3744_1_408 p L) (ec83087_3744_1_721 p) (ec83087_3744_1_811 p L r)) (ec83087_3744_1_921 p L r)

private theorem ec83087_3744_1_1004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_3744_1_634) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_787 p L ec83087_3744_1_634 Bool.false (nat_lit 19660799) (ec83087_3744_1_993 p L hL)

private theorem ec83087_3744_1_1005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_585 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_643 ec83087_3744_1_585) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_643 ec83087_3744_1_585 Bool.false Bool.false (ec83087_3744_1_992 p L)

private theorem ec83087_3744_1_1006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_601) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_601 Bool.false (nat_lit 6399) (ec83087_3744_1_998 p L r)

private theorem ec83087_3744_1_1007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real ec83087_3744_1_25 ec83087_3744_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_401 ec83087_3744_1_442) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_885 p L r (ec83087_3744_1_833 p L r)

private theorem ec83087_3744_1_1008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_401 ec83087_3744_1_442) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1007 p L r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec83087_3744_1_1009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 1572863999)) ec83087_3744_1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_627 Bool.false (nat_lit 1572863999) (ec83087_3744_1_1000 p L)

private theorem ec83087_3744_1_1010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 83199)) ec83087_3744_1_583) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_583 Bool.false (nat_lit 83199) (ec83087_3744_1_1008 p L r)

private theorem ec83087_3744_1_1011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_716 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_638 ec83087_3744_1_716) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_785 p L ec83087_3744_1_638 ec83087_3744_1_716 Bool.false Bool.true (ec83087_3744_1_1004 p L hL)

private theorem ec83087_3744_1_1012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_677 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_633 ec83087_3744_1_677) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_633 ec83087_3744_1_677 Bool.false Bool.true (ec83087_3744_1_1009 p L)

private theorem ec83087_3744_1_1013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_592 ec83087_3744_1_619) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_592 ec83087_3744_1_619 Bool.false Bool.false (ec83087_3744_1_1010 p L r)

private theorem ec83087_3744_1_1014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_589 p) (Nat.add ec83087_3744_1_463 ec83087_3744_1_457) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_3744_1_597 p ec83087_3744_1_463 ec83087_3744_1_457 Bool.true Bool.true (ec83087_3744_1_597 p ec83087_3744_1_257 ec83087_3744_1_353 Bool.false Bool.true (ec83087_3744_1_599 p ec83087_3744_1_234 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3744_1_589 p) ec83087_3744_1_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_3744_1_216 (nat_lit 0) (ec83087_3744_1_587 p ec83087_3744_1_19 ec83087_3744_1_109 ec83087_3744_1_168 (ec83087_3744_1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_3744_1_589 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_3744_1_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec83087_3744_1_599 p ec83087_3744_1_337 Bool.true (nat_lit 4095) (ec83087_3744_1_593 p ec83087_3744_1_285 ec83087_3744_1_94 ec83087_3744_1_254 ec83087_3744_1_213 (ec83087_3744_1_595 p ec83087_3744_1_277 ec83087_3744_1_239 (nat_lit 10) (ec83087_3744_1_587 p ec83087_3744_1_40 ec83087_3744_1_277 ec83087_3744_1_300 (ec83087_3744_1_710 p))) (ec83087_3744_1_598 p ec83087_3744_1_59 ec83087_3744_1_185 (nat_lit 7) (ec83087_3744_1_765 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_3744_1_49 ec83087_3744_1_366 (Nat.add ec83087_3744_1_163 ec83087_3744_1_136) ec83087_3744_1_285 ec83087_3744_1_94 (Nat.mul (nat_lit 10) ec83087_3744_1_142) (Nat.mul (nat_lit 7) ec83087_3744_1_80) (ec83087_3744_1_419 ec83087_3744_1_277 ec83087_3744_1_142 (nat_lit 10) (ec83087_3744_1_403 ec83087_3744_1_20 ec83087_3744_1_277 ec83087_3744_1_154 ec83087_3744_1_407)) (ec83087_3744_1_423 ec83087_3744_1_59 ec83087_3744_1_80 (nat_lit 7) (ec83087_3744_1_405 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_3744_1_630)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_3744_1_406 ec83087_3744_1_289 ec83087_3744_1_96 ec83087_3744_1_163 ec83087_3744_1_136 (ec83087_3744_1_423 ec83087_3744_1_277 ec83087_3744_1_112 (nat_lit 100) (ec83087_3744_1_405 ec83087_3744_1_20 ec83087_3744_1_277 ec83087_3744_1_154 ec83087_3744_1_407)) (ec83087_3744_1_419 ec83087_3744_1_59 ec83087_3744_1_83 (nat_lit 70) (ec83087_3744_1_403 (nat_lit 1) ec83087_3744_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_3744_1_630)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec83087_3744_1_988 p)

private theorem ec83087_3744_1_1015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real ec83087_3744_1_26 ec83087_3744_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_622 ec83087_3744_1_493) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_946 p L r (ec83087_3744_1_752 p L r ec83087_3744_1_276 ec83087_3744_1_26 (ec83087_3744_1_713 p) (ec83087_3744_1_813 p L r))

private theorem ec83087_3744_1_1016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_622 ec83087_3744_1_493) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1015 p L r ec83087_3744_1_191

private theorem ec83087_3744_1_1017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_299 p) (ec83087_3744_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_517 ec83087_3744_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_886 p L (ec83087_3744_1_874 p L)

private theorem ec83087_3744_1_1018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT ec83087_3744_1_100 (ec83087_3744_1_280 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_418 ec83087_3744_1_554) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_980 p L (ec83087_3744_1_809 p L)

private theorem ec83087_3744_1_1019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_280 p) ec83087_3744_1_104) (Nat.add ec83087_3744_1_554 ec83087_3744_1_411) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_788 p L (ec83087_3744_1_280 p) ec83087_3744_1_104 ec83087_3744_1_554 ec83087_3744_1_411 (ec83087_3744_1_809 p L) (ec83087_3744_1_970 p L)

private theorem ec83087_3744_1_1020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_517 ec83087_3744_1_504) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1017 p L (ec83087_3744_1_247 p)

private theorem ec83087_3744_1_1021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_669) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_669 Bool.false (nat_lit 6399) (ec83087_3744_1_1016 p L r)

private theorem ec83087_3744_1_1022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real (ec83087_3744_1_357 p) (ec83087_3744_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_376 ec83087_3744_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_908 p L r (ec83087_3744_1_862 p L r)

private theorem ec83087_3744_1_1023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_376 ec83087_3744_1_412) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1022 p L r (ec83087_3744_1_350 p)

private theorem ec83087_3744_1_1024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_502 ec83087_3744_1_616) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1003 p L r (ec83087_3744_1_805 p L hL)

private theorem ec83087_3744_1_1025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_3744_1_632) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_632 Bool.false (nat_lit 65535) (ec83087_3744_1_1020 p L)

private theorem ec83087_3744_1_1026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_575) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_575 Bool.false (nat_lit 6399) (ec83087_3744_1_1023 p L r)

private theorem ec83087_3744_1_1027 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_672 ec83087_3744_1_642) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_672 ec83087_3744_1_642 Bool.false Bool.false (ec83087_3744_1_1021 p L r)

private theorem ec83087_3744_1_1028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_668) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_668 Bool.false (nat_lit 6399) (ec83087_3744_1_1024 p L hL r)

private theorem ec83087_3744_1_1029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_3744_1_338 (ec83087_3744_1_299 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_3744_1_114 (ec83087_3744_1_576 p) (Nat.add ec83087_3744_1_463 ec83087_3744_1_457) ec83087_3744_1_338 (ec83087_3744_1_299 p) (Nat.add ec83087_3744_1_196 ec83087_3744_1_248) (ec83087_3744_1_144 ec83087_3744_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_3744_1_589 p) ec83087_3744_1_109 ec83087_3744_1_287 ec83087_3744_1_196 ec83087_3744_1_248 (ec83087_3744_1_588 p ec83087_3744_1_19 ec83087_3744_1_109 ec83087_3744_1_168 (ec83087_3744_1_734 p)) (ec83087_3744_1_598 p ec83087_3744_1_277 ec83087_3744_1_243 (nat_lit 64) (ec83087_3744_1_588 p ec83087_3744_1_40 ec83087_3744_1_277 ec83087_3744_1_300 (ec83087_3744_1_710 p)))) (ec83087_3744_1_587 p ec83087_3744_1_76 (ec83087_3744_1_299 p) ec83087_3744_1_449 (ec83087_3744_1_591 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_3744_1_1014 p)

private theorem ec83087_3744_1_1030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2470228) ec83087_3744_1_354 (Nat.add (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) (Nat.mul (Nat.succ n) (Nat.add (ec83087_3744_1_358 ec83087_3744_1_317) (Nat.add ec83087_3744_1_507 ec83087_3744_1_414))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) Bool.true → @LT.lt Real Real.instLT (ec83087_3744_1_544 p L) (ec83087_3744_1_251 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_996 p L r (ec83087_3744_1_751 p L r ec83087_3744_1_317 (ec83087_3744_1_251 p L r) (ec83087_3744_1_733 p L) (ec83087_3744_1_807 p L r))

private theorem ec83087_3744_1_1031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2470228) ec83087_3744_1_354 (Nat.add (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) (Nat.mul (Nat.succ (nat_lit 6399)) (Nat.add (ec83087_3744_1_358 ec83087_3744_1_317) (Nat.add ec83087_3744_1_507 ec83087_3744_1_414))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) Bool.true → @LT.lt Real Real.instLT (ec83087_3744_1_544 p L) (ec83087_3744_1_251 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1030 p L r (nat_lit 6399)

private theorem ec83087_3744_1_1032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2470228) ec83087_3744_1_354 (ec83087_3744_1_746 p L r)) (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) Bool.true → @LT.lt Real Real.instLT (ec83087_3744_1_544 p L) (ec83087_3744_1_251 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1031 p L r ((by decide +kernel))

private theorem ec83087_3744_1_1033 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_694 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_637 ec83087_3744_1_694) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_637 ec83087_3744_1_694 Bool.false Bool.false (ec83087_3744_1_1025 p L)

private theorem ec83087_3744_1_1034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_605 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_578 ec83087_3744_1_605) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_578 ec83087_3744_1_605 Bool.false Bool.false (ec83087_3744_1_1026 p L r)

private theorem ec83087_3744_1_1035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_22 L) (ec83087_3744_1_357 p))) (Nat.add ec83087_3744_1_546 ec83087_3744_1_388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3744_1_775 p L) (ec83087_3744_1_22 L) (ec83087_3744_1_357 p) ec83087_3744_1_546 ec83087_3744_1_388 (ec83087_3744_1_778 p L ec83087_3744_1_322 (ec83087_3744_1_22 L) (ec83087_3744_1_738 p L) (ec83087_3744_1_812 p L)) (ec83087_3744_1_967 p L)

private theorem ec83087_3744_1_1036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_88 p) ec83087_3744_1_32) (Nat.add ec83087_3744_1_509 ec83087_3744_1_448) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_869 p L (ec83087_3744_1_924 p L)

private theorem ec83087_3744_1_1037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LT.lt Real Real.instLT ec83087_3744_1_91 ec83087_3744_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_372 ec83087_3744_1_421) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_917 p L r (ec83087_3744_1_882 p L r)

private theorem ec83087_3744_1_1038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_372 ec83087_3744_1_421) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1037 p L r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec83087_3744_1_1039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_3744_1_280 p) ec83087_3744_1_100 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_3744_1_280 p) ec83087_3744_1_100) (ec83087_3744_1_299 p) ec83087_3744_1_338 (ec83087_3744_1_45 (nat_lit 64) (ec83087_3744_1_280 p) ec83087_3744_1_59 ((ec83087_3744_1_245 p).1 (ec83087_3744_1_796 p))) (ec83087_3744_1_1029 p)

private theorem ec83087_3744_1_1040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_3744_1_100 (ec83087_3744_1_280 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_3744_1_280 p) ec83087_3744_1_100 (ec83087_3744_1_1039 p)

private theorem ec83087_3744_1_1041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3744_1_775 p L) (ec83087_3744_1_408 p L) ec83087_3744_1_541 → @Eq Real (ec83087_3744_1_408 p L) (ec83087_3744_1_385 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_618 ec83087_3744_1_541) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_783 p L (ec83087_3744_1_385 p L) (ec83087_3744_1_408 p L) ec83087_3744_1_618 ec83087_3744_1_541 (ec83087_3744_1_1035 p L)

private theorem ec83087_3744_1_1042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 2252)) ec83087_3744_1_574) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_574 Bool.true (nat_lit 2252) (ec83087_3744_1_1038 p L r)

private theorem ec83087_3744_1_1043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3744_1_32 ec83087_3744_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_446 ec83087_3744_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_929 p L (ec83087_3744_1_922 p L)

private theorem ec83087_3744_1_1044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_446 ec83087_3744_1_471) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1043 p L ec83087_3744_1_97

private theorem ec83087_3744_1_1045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @Eq Real (ec83087_3744_1_344 p) (ec83087_3744_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_603 ec83087_3744_1_422) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_983 p L r (ec83087_3744_1_861 p L r)

private theorem ec83087_3744_1_1046 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_274 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec83087_3744_1_29 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_494 ec83087_3744_1_428) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_904 p L (ec83087_3744_1_962 p L)

private theorem ec83087_3744_1_1047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_494 ec83087_3744_1_428) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1046 p L (ec83087_3744_1_31 p ec83087_3744_1_34 ((by decide +kernel))).2.2.1

private theorem ec83087_3744_1_1048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_3744_1_611) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_611 Bool.false (nat_lit 19660799) (ec83087_3744_1_1044 p L)

private theorem ec83087_3744_1_1049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3744_1_25 ec83087_3744_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_460 ec83087_3744_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_923 p L (ec83087_3744_1_937 p L)

private theorem ec83087_3744_1_1050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_460 ec83087_3744_1_427) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1049 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec83087_3744_1_1051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_3744_1_608) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_608 Bool.false (nat_lit 19660799) (ec83087_3744_1_1047 p L)

private theorem ec83087_3744_1_1052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_273 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec83087_3744_1_29 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_430 ec83087_3744_1_466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_972 p L (ec83087_3744_1_907 p L)

private theorem ec83087_3744_1_1053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_430 ec83087_3744_1_466) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1052 p L (ec83087_3744_1_194 p).2.1

private theorem ec83087_3744_1_1054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 58982399)) ec83087_3744_1_604) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_604 Bool.false (nat_lit 58982399) (ec83087_3744_1_1050 p L)

private theorem ec83087_3744_1_1055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_617 ec83087_3744_1_607) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_617 ec83087_3744_1_607 Bool.false Bool.false (ec83087_3744_1_1048 p L)

private theorem ec83087_3744_1_1056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_603 ec83087_3744_1_422) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1045 p L r (ec83087_3744_1_798 p)

private theorem ec83087_3744_1_1057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_298 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_281 p) ec83087_3744_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_529 ec83087_3744_1_631) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_865 p L (ec83087_3744_1_1001 p L)

private theorem ec83087_3744_1_1058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_3744_1_606) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_606 Bool.false (nat_lit 19660799) (ec83087_3744_1_1053 p L)

private theorem ec83087_3744_1_1059 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_529 ec83087_3744_1_631) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1057 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_3744_1_281 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_3744_1_37 p) ec83087_3744_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec83087_3744_1_1060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.mul (Nat.succ (nat_lit 6399)) ec83087_3744_1_653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_763 p L r ec83087_3744_1_653 Bool.false (nat_lit 6399) (ec83087_3744_1_1056 p L r)

private theorem ec83087_3744_1_1061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 1572863999)) ec83087_3744_1_680) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_680 Bool.true (nat_lit 1572863999) (ec83087_3744_1_1059 p L)

private theorem ec83087_3744_1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_613 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_610 ec83087_3744_1_613) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_610 ec83087_3744_1_613 Bool.false Bool.false (ec83087_3744_1_1058 p L)

private theorem ec83087_3744_1_1063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_665 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_682 ec83087_3744_1_665) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_682 ec83087_3744_1_665 Bool.true Bool.false (ec83087_3744_1_1061 p L)

private theorem ec83087_3744_1_1064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_408 p L) (ec83087_3744_1_385 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_618 ec83087_3744_1_541) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1041 p L (ec83087_3744_1_779 p L ec83087_3744_1_316 (ec83087_3744_1_408 p L) (ec83087_3744_1_732 p) (ec83087_3744_1_814 p L))

private theorem ec83087_3744_1_1065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_672 ec83087_3744_1_642) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1027 p L r (ec83087_3744_1_849 p L r)

private theorem ec83087_3744_1_1066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_357 p) (ec83087_3744_1_351 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_440 ec83087_3744_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_955 p L (ec83087_3744_1_968 p L)

private theorem ec83087_3744_1_1067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_440 ec83087_3744_1_395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1066 p L (ec83087_3744_1_350 p)

private theorem ec83087_3744_1_1068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_719 ec83087_3744_1_693) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_719 ec83087_3744_1_693 Bool.false Bool.false (ec83087_3744_1_1065 p L r)

private theorem ec83087_3744_1_1069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_602 ec83087_3744_1_397) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1002 p L r (ec83087_3744_1_919 p L r)

private theorem ec83087_3744_1_1070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_685 ec83087_3744_1_670) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_866 p L hL r (ec83087_3744_1_1028 p L hL r)

private theorem ec83087_3744_1_1071 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT ec83087_3744_1_289 ec83087_3744_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_438 ec83087_3744_1_420) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_964 p L (ec83087_3744_1_969 p L)

private theorem ec83087_3744_1_1072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_438 ec83087_3744_1_420) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1071 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec83087_3744_1_1073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_3744_1_582) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_582 Bool.false (nat_lit 19660799) (ec83087_3744_1_1067 p L)

private theorem ec83087_3744_1_1074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_3744_1_299 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_280 p) ec83087_3744_1_104) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_510 ec83087_3744_1_626) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_903 p L (ec83087_3744_1_1019 p L)

private theorem ec83087_3744_1_1075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_510 ec83087_3744_1_626) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1074 p L ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_3744_1_280 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_3744_1_41 p) ec83087_3744_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec83087_3744_1_1076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_644 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_650 ec83087_3744_1_644) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_650 ec83087_3744_1_644 Bool.true Bool.true (ec83087_3744_1_1069 p L r)

private theorem ec83087_3744_1_1077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 589823)) ec83087_3744_1_586) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_586 Bool.true (nat_lit 589823) (ec83087_3744_1_1072 p L)

private theorem ec83087_3744_1_1078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_618 ec83087_3744_1_541) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_1064 p L (ec83087_3744_1_805 p L hL)

private theorem ec83087_3744_1_1079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_623 ec83087_3744_1_612) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_966 p L r (ec83087_3744_1_984 p L r)

private theorem ec83087_3744_1_1080 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_3744_1_676) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_787 p L ec83087_3744_1_676 Bool.false (nat_lit 19660799) (ec83087_3744_1_1078 p L hL)

private theorem ec83087_3744_1_1081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_717 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_600 ec83087_3744_1_717) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_600 ec83087_3744_1_717 Bool.true Bool.false (ec83087_3744_1_1077 p L)

private theorem ec83087_3744_1_1082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_628 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_678 ec83087_3744_1_628) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_785 p L ec83087_3744_1_678 ec83087_3744_1_628 Bool.false Bool.true (ec83087_3744_1_1080 p L hL)

private theorem ec83087_3744_1_1083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_592 ec83087_3744_1_619) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1013 p L r (ec83087_3744_1_950 p L r)

private theorem ec83087_3744_1_1084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_426 ec83087_3744_1_577) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_918 p L r (ec83087_3744_1_1042 p L r)

private theorem ec83087_3744_1_1085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_3744_1_344 p) (ec83087_3744_1_188 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_437 ec83087_3744_1_621) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_943 p L (ec83087_3744_1_1036 p L)

private theorem ec83087_3744_1_1086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_437 ec83087_3744_1_621) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1085 p L (ec83087_3744_1_798 p)

private theorem ec83087_3744_1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_636 ec83087_3744_1_656) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_884 p L r (ec83087_3744_1_1060 p L r)

private theorem ec83087_3744_1_1088 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_3744_1_664) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_664 Bool.false (nat_lit 19660799) (ec83087_3744_1_1086 p L)

private theorem ec83087_3744_1_1089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_728 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_711 ec83087_3744_1_728) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_711 ec83087_3744_1_728 Bool.false Bool.false (ec83087_3744_1_1087 p L r)

private theorem ec83087_3744_1_1090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_578 ec83087_3744_1_605) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1034 p L r (ec83087_3744_1_1006 p L r)

private theorem ec83087_3744_1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_681 ec83087_3744_1_686) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_681 ec83087_3744_1_686 Bool.false Bool.false (ec83087_3744_1_1090 p L r)

private theorem ec83087_3744_1_1092 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_418 ec83087_3744_1_554) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1018 p L (ec83087_3744_1_1040 p)

private theorem ec83087_3744_1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.mul (Nat.succ (nat_lit 1030792151039999998)) ec83087_3744_1_625) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_787 p L ec83087_3744_1_625 Bool.true (nat_lit 1030792151039999998) (ec83087_3744_1_1092 p L)

private theorem ec83087_3744_1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_600 ec83087_3744_1_717) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1081 p L (ec83087_3744_1_982 p L)

private theorem ec83087_3744_1_1095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_643 ec83087_3744_1_585) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1005 p L (ec83087_3744_1_1073 p L)

private theorem ec83087_3744_1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_633 ec83087_3744_1_677) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1012 p L (ec83087_3744_1_1075 p L)

private theorem ec83087_3744_1_1097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_617 ec83087_3744_1_607) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1055 p L (ec83087_3744_1_1054 p L)

private theorem ec83087_3744_1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_736 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_690 ec83087_3744_1_736) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_690 ec83087_3744_1_736 Bool.false Bool.true (ec83087_3744_1_1097 p L)

private theorem ec83087_3744_1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_610 ec83087_3744_1_613) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1062 p L (ec83087_3744_1_1051 p L)

private theorem ec83087_3744_1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_689 ec83087_3744_1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_689 ec83087_3744_1_724 Bool.false Bool.false (ec83087_3744_1_1099 p L)

private theorem ec83087_3744_1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_719 ec83087_3744_1_693) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1068 p L r (ec83087_3744_1_1079 p L r)

private theorem ec83087_3744_1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_766 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_741 ec83087_3744_1_766) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_741 ec83087_3744_1_766 Bool.false Bool.false (ec83087_3744_1_1101 p L r)

private theorem ec83087_3744_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_648 ec83087_3744_1_718) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_949 p L (ec83087_3744_1_1096 p L)

private theorem ec83087_3744_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_650 ec83087_3744_1_644) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1076 p L r (ec83087_3744_1_1084 p L r)

private theorem ec83087_3744_1_1105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_730 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_712 ec83087_3744_1_730) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_712 ec83087_3744_1_730 Bool.true Bool.false (ec83087_3744_1_1104 p L r)

private theorem ec83087_3744_1_1106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_682 ec83087_3744_1_665) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1063 p L (ec83087_3744_1_1088 p L)

private theorem ec83087_3744_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_735 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_725 ec83087_3744_1_735) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_725 ec83087_3744_1_735 Bool.true Bool.true (ec83087_3744_1_1106 p L)

private theorem ec83087_3744_1_1108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_711 ec83087_3744_1_728) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1089 p L r (ec83087_3744_1_1070 p L hL r)

private theorem ec83087_3744_1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_637 ec83087_3744_1_694) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1033 p L (ec83087_3744_1_1095 p L)

private theorem ec83087_3744_1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_681 ec83087_3744_1_686) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1091 p L r (ec83087_3744_1_1083 p L r)

private theorem ec83087_3744_1_1111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_678 ec83087_3744_1_628) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_1082 p L hL (ec83087_3744_1_1093 p L)

private theorem ec83087_3744_1_1112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_638 ec83087_3744_1_716) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_1011 p L hL (ec83087_3744_1_1111 p L hL)

private theorem ec83087_3744_1_1113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_690 ec83087_3744_1_736) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1098 p L (ec83087_3744_1_1103 p L)

private theorem ec83087_3744_1_1114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) ec83087_3744_1_774 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_767 ec83087_3744_1_774) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L ec83087_3744_1_767 ec83087_3744_1_774 Bool.true Bool.true (ec83087_3744_1_1113 p L)

private theorem ec83087_3744_1_1115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_689 ec83087_3744_1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_1100 p L (ec83087_3744_1_1109 p L)

private theorem ec83087_3744_1_1116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_741 ec83087_3744_1_766) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1102 p L r (ec83087_3744_1_1108 p L hL r)

private theorem ec83087_3744_1_1117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_712 ec83087_3744_1_730) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1105 p L r (ec83087_3744_1_1110 p L r)

private theorem ec83087_3744_1_1118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) ec83087_3744_1_792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_761 p L r ec83087_3744_1_770 ec83087_3744_1_792 Bool.true Bool.false (ec83087_3744_1_1117 p L r)

private theorem ec83087_3744_1_1119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_725 ec83087_3744_1_735) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_1107 p L (ec83087_3744_1_1112 p L hL)

private theorem ec83087_3744_1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_748 p L r) (Nat.add ec83087_3744_1_770 ec83087_3744_1_792) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1118 p L r (ec83087_3744_1_1116 p L hL r)

private theorem ec83087_3744_1_1121 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add ec83087_3744_1_767 ec83087_3744_1_774) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_3744_1_1114 p L (ec83087_3744_1_1119 p L hL)

private theorem ec83087_3744_1_1122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LT.lt Real Real.instLT (ec83087_3744_1_544 p L) (ec83087_3744_1_251 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_1032 p L r (ec83087_3744_1_1120 p L hL r)

private theorem ec83087_3744_1_1123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_3744_1_238 p L r) (ec83087_3744_1_404 p L) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_3744_1_238 p L r) (ec83087_3744_1_404 p L)) (ec83087_3744_1_251 p L r) (ec83087_3744_1_544 p L) (ec83087_3744_1_45 (nat_lit 1) (ec83087_3744_1_238 p L r) (ec83087_3744_1_396 p L) (ec83087_3744_1_679 p L hL r)) (ec83087_3744_1_1122 p L hL r)

private theorem ec83087_3744_1_1124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @LT.lt Real Real.instLT (ec83087_3744_1_404 p L) (ec83087_3744_1_238 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_3744_1_238 p L r) (ec83087_3744_1_404 p L) (ec83087_3744_1_1123 p L hL r)

private theorem ec83087_3744_1_1125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) (Nat.add ec83087_3744_1_232 ec83087_3744_1_275) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_702 p L r (ec83087_3744_1_404 p L) (ec83087_3744_1_238 p L r) ec83087_3744_1_232 ec83087_3744_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3744_1_699 p L r) (ec83087_3744_1_396 p L) ec83087_3744_1_210 (nat_lit 2) (ec83087_3744_1_697 p L r (nat_lit 1) (ec83087_3744_1_396 p L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec83087_3744_1_800 p L r))) (ec83087_3744_1_700 p L r ec83087_3744_1_139 (ec83087_3744_1_238 p L r) (ec83087_3744_1_683 p L r) (ec83087_3744_1_701 p L r)) (ec83087_3744_1_1124 p L hL r)

private theorem ec83087_3744_1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) (Nat.add ec83087_3744_1_348 ec83087_3744_1_369) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_703 p L r ec83087_3744_1_348 ec83087_3744_1_369 Bool.false Bool.true (ec83087_3744_1_704 p L r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_3744_1_396 p L)) (ec83087_3744_1_410 p L) ec83087_3744_1_218 ec83087_3744_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_3744_1_699 p L r) (ec83087_3744_1_396 p L) ec83087_3744_1_218 (ec83087_3744_1_801 p L r)) (ec83087_3744_1_700 p L r ec83087_3744_1_75 (ec83087_3744_1_410 p L) (ec83087_3744_1_651 p L r) (ec83087_3744_1_772 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule_q842 (ec83087_3744_1_387 p L))) (ec83087_3744_1_1125 p L hL r)

private theorem ec83087_3744_1_1127 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_775 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3744_1_785 p L

private theorem ec83087_3744_1_1131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) ec83087_3744_1_75 (ec83087_3744_1_651 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_790 p L r

private theorem ec83087_3744_1_1132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3744_1_153 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_700 p L r

private theorem ec83087_3744_1_1133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) ec83087_3744_1_38 (ec83087_3744_1_624 p L r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_794 p L r

private theorem ec83087_3744_1_1134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3744_1_153 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_697 p L r

private theorem ec83087_3744_1_1137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3744_1_699 p L r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) ↦ ec83087_3744_1_703 p L r

private theorem ec83087_3744_1_1139_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → ∀ (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)), Not (@LE.le Real Real.instLE (ec83087_3744_1_266 p) (ec83087_3744_1_533 p L r)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.ABC.Effective.Params.s p)) (h : Not (@LE.le Real Real.instLE (ec83087_3744_1_266 p) (ec83087_3744_1_533 p L r))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 76059036013693764028385134178610708480) ec83087_3744_1_375 (ec83087_3744_1_773 p L) (Nat.add ec83087_3744_1_791 ec83087_3744_1_793) (ec83087_3744_1_1127 p L ec83087_3744_1_791 ec83087_3744_1_793 Bool.true Bool.true (ec83087_3744_1_1127 p L ec83087_3744_1_747 ec83087_3744_1_744 Bool.true Bool.false (ec83087_3744_1_1127 p L ec83087_3744_1_674 ec83087_3744_1_731 Bool.true Bool.true (ec83087_3744_1_1127 p L ec83087_3744_1_639 ec83087_3744_1_435 Bool.false Bool.true (ec83087_3744_1_787 p L ec83087_3744_1_635 Bool.false (nat_lit 19660799) (ec83087_3744_1_995 p L (ec83087_3744_1_45 (nat_lit 0) (ec83087_3744_1_1130 p L) (ec83087_3744_1_266 p) (ec83087_3744_1_804 p L hL) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 24) ec83087_3744_1_153 (ec83087_3744_1_692 p L r) (Nat.add ec83087_3744_1_581 ec83087_3744_1_550) (ec83087_3744_1_1130 p L) (ec83087_3744_1_266 p) ec83087_3744_1_218 (ec83087_3744_1_189 ec83087_3744_1_38) (ec83087_3744_1_801 p L r) (ec83087_3744_1_1134 p L r ec83087_3744_1_38 (ec83087_3744_1_266 p) (ec83087_3744_1_1136 p L r) (ec83087_3744_1_1131 p L r)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec83087_3744_1_1137 p L r ec83087_3744_1_581 ec83087_3744_1_550 Bool.true Bool.true (ec83087_3744_1_1137 p L r ec83087_3744_1_343 ec83087_3744_1_489 Bool.true Bool.false (ec83087_3744_1_702 p L r (ec83087_3744_1_1138 p L r) (ec83087_3744_1_266 p) ec83087_3744_1_230 ec83087_3744_1_253 (ec83087_3744_1_1134 p L r ec83087_3744_1_1 (ec83087_3744_1_1138 p L r) (ec83087_3744_1_1128 p L) (ec83087_3744_1_1133 p L r)) (ec83087_3744_1_1132 p L r ec83087_3744_1_38 (ec83087_3744_1_266 p) (ec83087_3744_1_1136 p L r) (ec83087_3744_1_1131 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_3744_1_266 p) (ec83087_3744_1_1138 p L r) h)) (ec83087_3744_1_704 p L r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_3744_1_1129 p L) (ec83087_3744_1_1135 p L r)) (ec83087_3744_1_1138 p L r) ec83087_3744_1_386 ec83087_3744_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3744_1_699 p L r) (ec83087_3744_1_1129 p L) (ec83087_3744_1_1135 p L r) ec83087_3744_1_264 ec83087_3744_1_279 (ec83087_3744_1_1134 p L r ec83087_3744_1_75 (ec83087_3744_1_1129 p L) (ec83087_3744_1_651 p L r) (ec83087_3744_1_772 p L r)) (ec83087_3744_1_1134 p L r ec83087_3744_1_139 (ec83087_3744_1_1135 p L r) (ec83087_3744_1_683 p L r) (ec83087_3744_1_701 p L r))) (ec83087_3744_1_1132 p L r ec83087_3744_1_1 (ec83087_3744_1_1138 p L r) (ec83087_3744_1_1128 p L) (ec83087_3744_1_1133 p L r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_3744_1_1129 p L) (ec83087_3744_1_1135 p L r)))) (ec83087_3744_1_1126 p L hL r)))))) (ec83087_3744_1_985 p L)) (ec83087_3744_1_1094 p L)) (ec83087_3744_1_1115 p L)) (ec83087_3744_1_1121 p L hL)) ((by decide +kernel))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_3744_1_1139_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_3744_1_1139_q842_oai
