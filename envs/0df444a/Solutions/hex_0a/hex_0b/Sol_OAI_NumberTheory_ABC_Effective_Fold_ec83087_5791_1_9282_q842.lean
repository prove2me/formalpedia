-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9282_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:17.953873+00:00
-- url     : https://prove2.me/submissions/e8a46815-ba6b-4411-9356-deff29cf85dd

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
import Definitions.hex_18.hex_73.Def_OAIQ842AE015
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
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
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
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

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_5791_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_19 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (@LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

omit fit hP hm hL in
private theorem ec83087_5791_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_147 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

omit fit hP hm hL in
private theorem ec83087_5791_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_190 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec83087_5791_1_147 (nat_lit 0)

omit fit hP hm hL in
private theorem ec83087_5791_1_303 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec83087_5791_1_190 (nat_lit 64)

omit fit hP hm hL in
private theorem ec83087_5791_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_354 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec83087_5791_1_172 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_379 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s ec83087_5791_1_172 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_391 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_419 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_5791_1_172

omit fit hP hm hL in
private theorem ec83087_5791_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_205 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_481 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_551 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_562 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_577 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s ec83087_5791_1_336 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_606 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s ec83087_5791_1_392 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_622 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec83087_5791_1_514 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec83087_5791_1_514 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_514

omit fit hP hm hL in
private theorem ec83087_5791_1_634 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_648 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec83087_5791_1_460 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec83087_5791_1_460 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_460

omit fit hP hm hL in
private theorem ec83087_5791_1_654 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_661 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec83087_5791_1_534 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec83087_5791_1_534 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_534

omit fit hP hm hL in
private theorem ec83087_5791_1_662 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_666 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_668 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec83087_5791_1_392 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_701 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_5791_1_336 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_940 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_949 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_956 :
    @LE.le Real Real.instLE ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_964 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec83087_5791_1_940.1

omit fit hP hm hL in
private theorem ec83087_5791_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_222 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_143 p ec83087_5791_1_166 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_164 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_965 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_248 p) ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_969 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_208 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LE.le Real Real.instLE (ec83087_5791_1_248 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_248 p) ec83087_5791_1_163 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1183 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1182 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec83087_5791_1_1223 p ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec83087_5791_1_1223 p ℓ)).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1315 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1387 :
    ∀ (m : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_1270 (ec83087_5791_1_144 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_1270 (ec83087_5791_1_144 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec83087_5791_1_1270 (ec83087_5791_1_144 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1242 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1283 p ℓ) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1283 p ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1283 p ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1283 p ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1283 p ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_1283 p ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1283 p ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1283 p ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5791_1_1271 ec83087_5791_1_169) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5791_1_169) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5791_1_169) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5791_1_1271 ec83087_5791_1_169 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5791_1_1546 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec83087_5791_1_1270) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec83087_5791_1_280)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1270 ec83087_5791_1_280 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

omit fit hP hm hL in
private theorem ec83087_5791_1_1703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1316 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1316 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_205 p) ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1315 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1315 p)).2.1 (ec83087_5791_1_1107 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1539 p m ℓ) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1539 p m ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1539 p m ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1539 p m ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1539 p m ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_1539 p m ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1539 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1539 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1747 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_335 ec83087_5791_1_1561 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1752 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1758 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1760 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1775 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1782 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 ec83087_5791_1_172 ec83087_5791_1_1650 :=
  ec83087_5791_1_379 ec83087_5791_1_1650

omit fit hP hm hL in
private theorem ec83087_5791_1_1797 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_172 d) :=
  ec83087_5791_1_352 ec83087_5791_1_1650

omit fit hP hm hL in
private theorem ec83087_5791_1_1803 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_172 d) :=
  ec83087_5791_1_419 ec83087_5791_1_1650

omit fit hP hm hL in
private theorem ec83087_5791_1_1812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1480 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.q p)).1 (ec83087_5791_1_19 p ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 75))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1834 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1842 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_249 ec83087_5791_1_1677 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1848 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1859 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1871 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_1971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (ec83087_5791_1_1482 p m ℓ).1 (ec83087_5791_1_1240 p ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1

omit fit hP hm hL in
private theorem ec83087_5791_1_2028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_152 p) (ec83087_5791_1_1304 p) (ec83087_5791_1_1474 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_1378 p) (ec83087_5791_1_141 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1341 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_141 p) (ec83087_5791_1_1378 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_638 ec83087_5791_1_1838 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2083 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2096 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2098 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2099 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2101 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2102 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1355 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1355 p) (ec83087_5791_1_248 p) (ec83087_5791_1_12 p) (ec83087_5791_1_1376 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) ec83087_5791_1_313 (ec83087_5791_1_1923 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2114 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225730970204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225730970204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_345 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2117 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_426 ec83087_5791_1_1915 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) ec83087_5791_1_427 (ec83087_5791_1_1918 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2123 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683006365700004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683006365700004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683006365700004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_427 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_366 ec83087_5791_1_1927 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) ec83087_5791_1_345 (ec83087_5791_1_1916 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3534095049019097088016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3534095049019097088016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3534095049019097088016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_313 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225730970204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225730970204) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_345 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683006365700004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683006365700004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683006365700004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3534095049019097088016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3534095049019097088016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3534095049019097088016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_313 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683006365700004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683006365700004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683006365700004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_427 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11068046444225730970204) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11068046444225730970204) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11068046444225730970204) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2157 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3534095049019097088016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3534095049019097088016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3534095049019097088016) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2149 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2172 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2174 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2175 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2131 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2112 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2181 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2190 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2198 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_227 ec83087_5791_1_2013 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2206 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_353 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) ec83087_5791_1_353 (ec83087_5791_1_2051 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_349 (ec83087_5791_1_2053 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_353 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2282 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2282 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2282 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_2304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_2328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_2351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2319 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2319 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_2424 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5791_1_1654 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5791_1_1521

omit fit hP hm hL in
private theorem ec83087_5791_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) (ec83087_5791_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) (ec83087_5791_1_1377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2506 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) ec83087_5791_1_795 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280)) (Nat.mul n ec83087_5791_1_795) :=
  ec83087_5791_1_2096 ec83087_5791_1_280 ec83087_5791_1_795

omit fit hP hm hL in
private theorem ec83087_5791_1_2526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  ec83087_5791_1_654 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  ec83087_5791_1_662 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2529 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_336 ec83087_5791_1_2310 :=
  ec83087_5791_1_577 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2531 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 d t :=
  ec83087_5791_1_551 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2540 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2561 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_336 (ec83087_5791_1_2380 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_577 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_654 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_662 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_551 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683010822148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683010822148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683010822148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_325 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_344 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683010822148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683010822148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683010822148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1178031683010822148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1178031683010822148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1178031683010822148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_325 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) ec83087_5791_1_325 (ec83087_5791_1_2390 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) ec83087_5791_1_344 (ec83087_5791_1_2407 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_344 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2627 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_562 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2639 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) ec83087_5791_1_392 (ec83087_5791_1_2425 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_606 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2606 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2606 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2606 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2606 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2606 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2606 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2606 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2649 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_634 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2652 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) d t :=
  fun (m : Nat) ↦ ec83087_5791_1_666 (ec83087_5791_1_2425 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2677 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2642 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2642 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2642 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2642 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2680 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2642 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2642 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2606 p) ec83087_5791_1_280 ec83087_5791_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2606 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_632) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2606 p) ec83087_5791_1_280 ec83087_5791_1_632

omit fit hP hm hL in
private theorem ec83087_5791_1_2889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) ec83087_5791_1_280 ec83087_5791_1_679 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2675 p ec83087_5791_1_280 ec83087_5791_1_679

omit fit hP hm hL in
private theorem ec83087_5791_1_2915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) ec83087_5791_1_372 (ec83087_5791_1_2781 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_637 (ec83087_5791_1_2768 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_637 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051583135748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051583135748) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_372 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_637 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2933 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051583135748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051583135748) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051583135748) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051583135748) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051583135748) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_372 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2914 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2914 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2914 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2914 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2914 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2914 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2914 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14602141493244828057612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14602141493244828057612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_568 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14602141493244828057612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14602141493244828057612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14602141493244828057612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14602141493244828057612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14602141493244828057612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_568 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) ec83087_5791_1_568 (ec83087_5791_1_2872 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3053 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_243 ec83087_5791_1_1284 :=
  ec83087_5791_1_1748 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747

omit fit hP hm hL in
private theorem ec83087_5791_1_3176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2914 p) ec83087_5791_1_280 ec83087_5791_1_694 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2914 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_694) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2914 p) ec83087_5791_1_280 ec83087_5791_1_694

omit fit hP hm hL in
private theorem ec83087_5791_1_3222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_172 ec83087_5791_1_1650 ec83087_5791_1_72 ec83087_5791_1_786 :=
  ec83087_5791_1_391 ec83087_5791_1_1650 ec83087_5791_1_72 ec83087_5791_1_1270 ec83087_5791_1_786 ec83087_5791_1_1782

omit fit hP hm hL in
private theorem ec83087_5791_1_3259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_3269 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) ec83087_5791_1_824 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280)) (Nat.mul n ec83087_5791_1_824) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3053 p) ec83087_5791_1_280 ec83087_5791_1_824

omit fit hP hm hL in
private theorem ec83087_5791_1_3310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_766 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842

omit fit hP hm hL in
private theorem ec83087_5791_1_3389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_562 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_606 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_666 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1242 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec83087_5791_1_969 p).1 (ec83087_5791_1_2047 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_3417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_634 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3392 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3392 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_3392 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3576 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3576 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3576 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_404 ec83087_5791_1_1545 :=
  ec83087_5791_1_2083 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068

omit fit hP hm hL in
private theorem ec83087_5791_1_3759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1256 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_158 p) (ec83087_5791_1_3415 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_171 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_3415 p) (ec83087_5791_1_158 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) ec83087_5791_1_237 (ec83087_5791_1_1666 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2142 p ec83087_5791_1_237 (ec83087_5791_1_157 p) (ec83087_5791_1_1666 p) (ec83087_5791_1_2120 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3764 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_188 ec83087_5791_1_1660 :=
  ec83087_5791_1_2157 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128

omit fit hP hm hL in
private theorem ec83087_5791_1_3766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) ec83087_5791_1_176 (ec83087_5791_1_1668 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2159 p ec83087_5791_1_176 (ec83087_5791_1_152 p) (ec83087_5791_1_1668 p) (ec83087_5791_1_2106 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_663 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_3576 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_663

omit fit hP hm hL in
private theorem ec83087_5791_1_3774 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_210 ec83087_5791_1_1675 :=
  ec83087_5791_1_2123 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117

omit fit hP hm hL in
private theorem ec83087_5791_1_3775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) ec83087_5791_1_242 (ec83087_5791_1_1282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2148 p ec83087_5791_1_242 (ec83087_5791_1_1308 p) (ec83087_5791_1_1282 p) (ec83087_5791_1_2132 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3807 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_84 ec83087_5791_1_812 :=
  ec83087_5791_1_1748 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108

omit fit hP hm hL in
private theorem ec83087_5791_1_3810 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_903 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198

omit fit hP hm hL in
private theorem ec83087_5791_1_3875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_251 (ec83087_5791_1_1750 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) ec83087_5791_1_168 (ec83087_5791_1_1743 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2260 p ec83087_5791_1_168 (ec83087_5791_1_363 p) (ec83087_5791_1_1743 p) (ec83087_5791_1_2251 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_29 ec83087_5791_1_838 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_29 (ec83087_5791_1_1805 p m ν ℓ) ec83087_5791_1_838 (ec83087_5791_1_2304 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_207 ec83087_5791_1_1280 :=
  ec83087_5791_1_2531 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529

omit fit hP hm hL in
private theorem ec83087_5791_1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_207 (ec83087_5791_1_1327 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) ec83087_5791_1_234 (ec83087_5791_1_1701 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2613 p ec83087_5791_1_234 (ec83087_5791_1_1381 p) (ec83087_5791_1_1701 p) (ec83087_5791_1_2615 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) ec83087_5791_1_214 (ec83087_5791_1_1696 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2623 p ec83087_5791_1_214 (ec83087_5791_1_1379 p) (ec83087_5791_1_1696 p) (ec83087_5791_1_2616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4069 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) ec83087_5791_1_172 (ec83087_5791_1_2193 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_2652 m ec83087_5791_1_172 (ec83087_5791_1_144 m) (ec83087_5791_1_2193 m) (ec83087_5791_1_2639 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) ec83087_5791_1_45 ec83087_5791_1_843 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2148 p ec83087_5791_1_45 (ec83087_5791_1_157 p) ec83087_5791_1_843 (ec83087_5791_1_3775 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_195 ec83087_5791_1_1281 :=
  ec83087_5791_1_2083 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697

omit fit hP hm hL in
private theorem ec83087_5791_1_4183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) ec83087_5791_1_27 ec83087_5791_1_800 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2159 p ec83087_5791_1_27 (ec83087_5791_1_1299 p) ec83087_5791_1_800 (ec83087_5791_1_3766 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_80 ec83087_5791_1_862 :=
  ec83087_5791_1_2157 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764

omit fit hP hm hL in
private theorem ec83087_5791_1_4187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_111 ec83087_5791_1_744 :=
  ec83087_5791_1_2123 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774

omit fit hP hm hL in
private theorem ec83087_5791_1_4192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) ec83087_5791_1_34 ec83087_5791_1_738 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2142 p ec83087_5791_1_34 (ec83087_5791_1_1304 p) ec83087_5791_1_738 (ec83087_5791_1_3762 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).1 (ec83087_5791_1_3760 p) ((ec83087_5791_1_965 p).1 (ec83087_5791_1_2047 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_4272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_319 ec83087_5791_1_2018 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2927 p ec83087_5791_1_319 (ec83087_5791_1_1381 p) ec83087_5791_1_2018 (ec83087_5791_1_2918 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) ec83087_5791_1_192 (ec83087_5791_1_1939 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2933 p ec83087_5791_1_192 (ec83087_5791_1_1534 p) (ec83087_5791_1_1939 p) (ec83087_5791_1_2915 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) ec83087_5791_1_38 ec83087_5791_1_845 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2260 p ec83087_5791_1_38 (ec83087_5791_1_1381 p) ec83087_5791_1_845 (ec83087_5791_1_3876 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_17 ec83087_5791_1_774 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1480 p).2.2.2.2.2.2.1 (ec83087_5791_1_4193 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) ec83087_5791_1_398 (ec83087_5791_1_2272 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3047 p ec83087_5791_1_398 (ec83087_5791_1_1308 p) (ec83087_5791_1_2272 p) (ec83087_5791_1_3052 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_1 ec83087_5791_1_798 :=
  ec83087_5791_1_2531 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014

omit fit hP hm hL in
private theorem ec83087_5791_1_4353 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_126 ec83087_5791_1_898 :=
  ec83087_5791_1_2083 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111

omit fit hP hm hL in
private theorem ec83087_5791_1_4370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_1 ec83087_5791_1_798 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) ec83087_5791_1_115 ec83087_5791_1_872 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2623 p ec83087_5791_1_115 (ec83087_5791_1_1316 p) ec83087_5791_1_872 (ec83087_5791_1_4053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) ec83087_5791_1_116 ec83087_5791_1_828 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2613 p ec83087_5791_1_116 (ec83087_5791_1_1315 p) ec83087_5791_1_828 (ec83087_5791_1_4052 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) ec83087_5791_1_252 (ec83087_5791_1_2508 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3268 p m ν ℓ ec83087_5791_1_252 (ec83087_5791_1_1534 p) (ec83087_5791_1_2508 p m ν ℓ) (ec83087_5791_1_3263 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4441 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2425 m) ec83087_5791_1_72 ec83087_5791_1_1386 :=
  fun (m : Nat) ↦ ec83087_5791_1_2652 m ec83087_5791_1_72 (ec83087_5791_1_1526 m) ec83087_5791_1_1386 (ec83087_5791_1_4069 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 (nat_lit 1)) :=
  ec83087_5791_1_2064 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353

omit fit hP hm hL in
private theorem ec83087_5791_1_4473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_219 (ec83087_5791_1_2429 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3417 p m ν ℓ ec83087_5791_1_219 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2429 p m ν ℓ) (ec83087_5791_1_3406 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_172 (ec83087_5791_1_2430 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3410 p m ν ℓ ec83087_5791_1_172 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2430 p m ν ℓ) (ec83087_5791_1_3395 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) ec83087_5791_1_75 ec83087_5791_1_790 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2933 p ec83087_5791_1_75 (ec83087_5791_1_1601 p) ec83087_5791_1_790 (ec83087_5791_1_4277 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_230 (ec83087_5791_1_2471 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3588 p m ν ℓ ec83087_5791_1_230 (ec83087_5791_1_2145 p m ν ℓ) (ec83087_5791_1_2471 p m ν ℓ) (ec83087_5791_1_3589 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_185 ec83087_5791_1_1384 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2927 p ec83087_5791_1_185 ec83087_5791_1_1289 ec83087_5791_1_1384 (ec83087_5791_1_4272 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_325 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2614 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1178031683010822148)) (ec83087_5791_1_4397 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_344 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2619 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec83087_5791_1_4396 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) ec83087_5791_1_173 (ec83087_5791_1_1351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3047 p ec83087_5791_1_173 (ec83087_5791_1_1601 p) (ec83087_5791_1_1351 p) (ec83087_5791_1_4332 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_372 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2937 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956965944901293051583135748)) (ec83087_5791_1_4538 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_101 ec83087_5791_1_745 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2927 p ec83087_5791_1_101 ec83087_5791_1_465 ec83087_5791_1_745 (ec83087_5791_1_4541 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) ec83087_5791_1_6 ec83087_5791_1_844 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3268 p m ν ℓ ec83087_5791_1_6 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_844 (ec83087_5791_1_4414 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_72 ec83087_5791_1_786 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3410 p m ν ℓ ec83087_5791_1_72 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_786 (ec83087_5791_1_4482 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2081 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 ec83087_5791_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3389 p m ν ℓ ec83087_5791_1_72 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_786 (ec83087_5791_1_4482 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_88 ec83087_5791_1_756 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3417 p m ν ℓ ec83087_5791_1_88 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_756 (ec83087_5791_1_4473 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) ec83087_5791_1_118 ec83087_5791_1_891 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3047 p ec83087_5791_1_118 (ec83087_5791_1_362 p) ec83087_5791_1_891 (ec83087_5791_1_4607 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_46 ec83087_5791_1_887 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3588 p m ν ℓ ec83087_5791_1_46 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_887 (ec83087_5791_1_4539 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_637 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2931 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 179753369602640)) (ec83087_5791_1_4672 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_568 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3044 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14602141493244828057612)) (ec83087_5791_1_4720 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3430 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4699 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3402 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532536598536)) (ec83087_5791_1_4704 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3592 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532541054980)) (ec83087_5791_1_4741 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4927 :
    @LT.lt Real Real.instLT ec83087_5791_1_1324 ec83087_5791_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (Nat.add ec83087_5791_1_875 ec83087_5791_1_690) ec83087_5791_1_1324 ec83087_5791_1_461 (Nat.mul (nat_lit 10) ec83087_5791_1_618) (Nat.mul (nat_lit 7) ec83087_5791_1_414) (ec83087_5791_1_1871 ec83087_5791_1_1289 ec83087_5791_1_618 (nat_lit 10) (ec83087_5791_1_1848 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1859 ec83087_5791_1_280 ec83087_5791_1_414 (nat_lit 7) (ec83087_5791_1_1834 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1841 ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_875 ec83087_5791_1_690 (ec83087_5791_1_1859 ec83087_5791_1_1289 ec83087_5791_1_545 (nat_lit 100) (ec83087_5791_1_1834 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1871 ec83087_5791_1_280 ec83087_5791_1_397 (nat_lit 70) (ec83087_5791_1_1848 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

omit fit hP hm hL in
private theorem ec83087_5791_1_5130 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (Nat.add ec83087_5791_1_943 ec83087_5791_1_1257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (nat_lit 0) (ec83087_5791_1_306 ec83087_5791_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_2211) (ec83087_5791_1_2206 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2211 ec83087_5791_1_943 ec83087_5791_1_1257 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2211 ec83087_5791_1_620 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2211 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_2211) (ec83087_5791_1_2190 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2211 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5791_1_280) ec83087_5791_1_1654 ec83087_5791_1_629 ec83087_5791_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2211 ec83087_5791_1_280 ec83087_5791_1_340 (nat_lit 10000000000) (ec83087_5791_1_2206 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810)) (ec83087_5791_1_2190 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1654 ec83087_5791_1_280 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5791_1_1521)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_5791_1_1654 (ec83087_5791_1_205 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_5791_1_5130

omit fit hP hm hL in
private theorem ec83087_5791_1_5333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) (Nat.add ec83087_5791_1_1181 ec83087_5791_1_1648) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3440 p m ν ℓ ec83087_5791_1_1181 ec83087_5791_1_1648 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3392 p m ν ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1805 p m ν ℓ) (nat_lit 0) ec83087_5791_1_1000 (ec83087_5791_1_3443 p m ν ℓ) (ec83087_5791_1_3430 p m ν ℓ ec83087_5791_1_172 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2430 p m ν ℓ) (ec83087_5791_1_3395 p m ν ℓ)) ((ec83087_5791_1_1713 p m ν ℓ).1 (ec83087_5791_1_1971 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 ν).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_3392 p m ν ℓ) (ec83087_5791_1_1965 p m ν ℓ) (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_1361 ec83087_5791_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3392 p m ν ℓ) ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ) ec83087_5791_1_609 ec83087_5791_1_1024 (ec83087_5791_1_3389 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4699 p m ν ℓ)) (ec83087_5791_1_3389 p m ν ℓ ec83087_5791_1_172 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2430 p m ν ℓ) (ec83087_5791_1_3395 p m ν ℓ))) (ec83087_5791_1_3430 p m ν ℓ ec83087_5791_1_72 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_786 (ec83087_5791_1_4482 p m ν ℓ)) (ec83087_5791_1_1970 p m ν ℓ))

omit fit hP hm hL in
private theorem ec83087_5791_1_5357 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1526 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_668 (ec83087_5791_1_2425 m) ec83087_5791_1_2287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1526 m) (nat_lit 0) ec83087_5791_1_937 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2642 m)) (ec83087_5791_1_2627 m ec83087_5791_1_72 (ec83087_5791_1_1526 m) ec83087_5791_1_1386 (ec83087_5791_1_4069 m)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_2677 m ec83087_5791_1_781 ec83087_5791_1_2005 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2642 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1270 (nat_lit 0) ec83087_5791_1_603 (ec83087_5791_1_2680 m) (ec83087_5791_1_2649 m (nat_lit 1) ec83087_5791_1_1270 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4441 m)) (ec83087_5791_1_354 ec83087_5791_1_1650 ec83087_5791_1_1577 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1270 (nat_lit 0) ec83087_5791_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_1789) (ec83087_5791_1_1803 ec83087_5791_1_72 ec83087_5791_1_1270 ec83087_5791_1_786 ec83087_5791_1_1782) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1789 ec83087_5791_1_945 ec83087_5791_1_1277 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1789 ec83087_5791_1_589 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1789 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_1789) (ec83087_5791_1_1797 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec83087_5791_1_3222) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_1789 ec83087_5791_1_453 ec83087_5791_1_1270 ec83087_5791_1_695 ec83087_5791_1_647 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1789 ec83087_5791_1_280 ec83087_5791_1_330 (nat_lit 2) (ec83087_5791_1_1803 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec83087_5791_1_3222)) (ec83087_5791_1_1797 ec83087_5791_1_72 ec83087_5791_1_1270 ec83087_5791_1_786 ec83087_5791_1_1782) ec83087_5791_1_1546)))) (ec83087_5791_1_2677 m ec83087_5791_1_1181 ec83087_5791_1_1648 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2642 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_144 m) (nat_lit 0) ec83087_5791_1_1000 (ec83087_5791_1_2680 m) (ec83087_5791_1_2649 m ec83087_5791_1_172 (ec83087_5791_1_144 m) (ec83087_5791_1_2193 m) (ec83087_5791_1_2639 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2642 m) (ec83087_5791_1_1380 m) (ec83087_5791_1_1526 m) ec83087_5791_1_1361 ec83087_5791_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_2642 m) ec83087_5791_1_1270 (ec83087_5791_1_144 m) ec83087_5791_1_609 ec83087_5791_1_1024 (ec83087_5791_1_2627 m (nat_lit 1) ec83087_5791_1_1270 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4441 m)) (ec83087_5791_1_2627 m ec83087_5791_1_172 (ec83087_5791_1_144 m) (ec83087_5791_1_2193 m) (ec83087_5791_1_2639 m))) (ec83087_5791_1_2649 m ec83087_5791_1_72 (ec83087_5791_1_1526 m) ec83087_5791_1_1386 (ec83087_5791_1_4069 m)) (ec83087_5791_1_1387 m))))

omit fit hP hm hL in
private theorem ec83087_5791_1_5361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_2081 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_668 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_2287 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_2081 p m ν ℓ) (nat_lit 0) ec83087_5791_1_937 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_3392 p m ν ℓ)) (ec83087_5791_1_4701 p m ν ℓ) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_3440 p m ν ℓ ec83087_5791_1_781 ec83087_5791_1_2005 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3392 p m ν ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_603 (ec83087_5791_1_3443 p m ν ℓ) (ec83087_5791_1_4792 p m ν ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842) (ec83087_5791_1_5333 p m ν ℓ))

omit fit hP hm hL in
private theorem ec83087_5791_1_5364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2081 p m ν ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2081 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_2081 p m ν ℓ)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_2081 p m ν ℓ) (ec83087_5791_1_5361 p m ν ℓ))

omit fit hP hm hL in
private theorem ec83087_5791_1_5398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) (Bool.or Bool.true Bool.true) :=
  ec83087_5791_1_2102 ec83087_5791_1_1607 ec83087_5791_1_2830 Bool.true Bool.true (ec83087_5791_1_2098 ec83087_5791_1_1541 Bool.true (nat_lit 12799) (ec83087_5791_1_2099 ec83087_5791_1_511 ec83087_5791_1_276 ec83087_5791_1_1032 ec83087_5791_1_1213 (ec83087_5791_1_2506 (nat_lit 69) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_146 ec83087_5791_1_1160 (nat_lit 100) (ec83087_5791_1_2079 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (Nat.add ec83087_5791_1_1408 ec83087_5791_1_1492) ec83087_5791_1_511 ec83087_5791_1_276 (Nat.mul (nat_lit 69) ec83087_5791_1_537) (Nat.mul (nat_lit 100) ec83087_5791_1_1004) (ec83087_5791_1_2181 ec83087_5791_1_280 ec83087_5791_1_537 (nat_lit 69) (ec83087_5791_1_2110 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2175 ec83087_5791_1_146 ec83087_5791_1_1004 (nat_lit 100) (ec83087_5791_1_2165 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2109 ec83087_5791_1_1408 ec83087_5791_1_1492 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2109 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_791 ec83087_5791_1_1045 (ec83087_5791_1_2175 ec83087_5791_1_280 ec83087_5791_1_678 (nat_lit 69) (ec83087_5791_1_2165 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2181 ec83087_5791_1_1289 ec83087_5791_1_907 (nat_lit 100) (ec83087_5791_1_2110 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2109 ec83087_5791_1_1390 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2109 ec83087_5791_1_1289 ec83087_5791_1_146 ec83087_5791_1_916 ec83087_5791_1_1056 (ec83087_5791_1_2165 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764) (ec83087_5791_1_2110 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_5791_1_2102 ec83087_5791_1_1651 ec83087_5791_1_2012 Bool.true Bool.false (ec83087_5791_1_2098 ec83087_5791_1_1598 Bool.true (nat_lit 99) (ec83087_5791_1_2099 ec83087_5791_1_430 ec83087_5791_1_278 ec83087_5791_1_992 ec83087_5791_1_1247 (ec83087_5791_1_2506 (nat_lit 20493) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_155 ec83087_5791_1_1230 (nat_lit 1280) (ec83087_5791_1_2079 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (Nat.add ec83087_5791_1_1495 ec83087_5791_1_1530) ec83087_5791_1_430 ec83087_5791_1_278 (Nat.mul (nat_lit 20493) ec83087_5791_1_631) (Nat.mul (nat_lit 1280) ec83087_5791_1_979) (ec83087_5791_1_1758 ec83087_5791_1_280 ec83087_5791_1_631 (nat_lit 20493) (ec83087_5791_1_1746 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1775 ec83087_5791_1_155 ec83087_5791_1_979 (nat_lit 1280) (ec83087_5791_1_1752 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1744 ec83087_5791_1_1495 ec83087_5791_1_1530 Bool.true Bool.false (ec83087_5791_1_1760 ec83087_5791_1_1403 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1744 ec83087_5791_1_430 ec83087_5791_1_258 ec83087_5791_1_874 ec83087_5791_1_1087 (ec83087_5791_1_1775 ec83087_5791_1_280 ec83087_5791_1_676 (nat_lit 20493) (ec83087_5791_1_1752 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1758 ec83087_5791_1_153 ec83087_5791_1_787 (nat_lit 12800) (ec83087_5791_1_1746 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (Nat.add ec83087_5791_1_1490 ec83087_5791_1_1575) ec83087_5791_1_430 ec83087_5791_1_258 (Nat.mul (nat_lit 20493) ec83087_5791_1_588) (Nat.mul (nat_lit 12800) ec83087_5791_1_971) (ec83087_5791_1_2170 ec83087_5791_1_280 ec83087_5791_1_588 (nat_lit 20493) (ec83087_5791_1_2105 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2172 ec83087_5791_1_153 ec83087_5791_1_971 (nat_lit 12800) (ec83087_5791_1_2152 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2140 ec83087_5791_1_1490 ec83087_5791_1_1575 Bool.true Bool.false (ec83087_5791_1_2174 ec83087_5791_1_1429 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2140 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_789 ec83087_5791_1_978 (ec83087_5791_1_2172 ec83087_5791_1_280 ec83087_5791_1_643 (nat_lit 69) (ec83087_5791_1_2152 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2170 ec83087_5791_1_1289 ec83087_5791_1_857 (nat_lit 100) (ec83087_5791_1_2105 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_5791_1_2174 ec83087_5791_1_1509 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_5791_1_2140 ec83087_5791_1_1339 ec83087_5791_1_256 ec83087_5791_1_1007 ec83087_5791_1_1176 (ec83087_5791_1_2172 ec83087_5791_1_1289 ec83087_5791_1_831 (nat_lit 594) (ec83087_5791_1_2152 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) (ec83087_5791_1_2170 ec83087_5791_1_153 ec83087_5791_1_1096 (nat_lit 256) (ec83087_5791_1_2105 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) ec83087_5791_1_964)))))) (ec83087_5791_1_1760 ec83087_5791_1_1461 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_1744 ec83087_5791_1_259 ec83087_5791_1_155 ec83087_5791_1_1088 ec83087_5791_1_1059 (ec83087_5791_1_1775 ec83087_5791_1_153 ec83087_5791_1_825 (nat_lit 10) (ec83087_5791_1_1752 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (ec83087_5791_1_1746 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747) ec83087_5791_1_481)))))) (ec83087_5791_1_2098 ec83087_5791_1_1934 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2066 ec83087_5791_1_886 ec83087_5791_1_156 ec83087_5791_1_1621 ec83087_5791_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_5791_1_2066 ec83087_5791_1_279 ec83087_5791_1_155 ec83087_5791_1_1205 ec83087_5791_1_1206 (ec83087_5791_1_2096 ec83087_5791_1_146 ec83087_5791_1_1130 (nat_lit 10) (ec83087_5791_1_2064 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (ec83087_5791_1_2064 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (ec83087_5791_1_2079 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111) ec83087_5791_1_949)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5438 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_257 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) ec83087_5791_1_458 ec83087_5791_1_257 (Nat.mul (nat_lit 5865) ec83087_5791_1_883) (Nat.mul (nat_lit 256) ec83087_5791_1_1022) (ec83087_5791_1_2101 ec83087_5791_1_280 ec83087_5791_1_883 (nat_lit 5865) (ec83087_5791_1_2079 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353)) (ec83087_5791_1_2096 ec83087_5791_1_156 ec83087_5791_1_1022 (nat_lit 256) (ec83087_5791_1_2064 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111)) (nat_lit 499) ((by decide +kernel)) ec83087_5791_1_5398

omit fit hP hm hL in
private theorem ec83087_5791_1_5451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_861 ec83087_5791_1_1089) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2530 ec83087_5791_1_458 ec83087_5791_1_257 ec83087_5791_1_861 ec83087_5791_1_1089 (ec83087_5791_1_2561 ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2527 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2540 ec83087_5791_1_156 ec83087_5791_1_760 (nat_lit 256) (ec83087_5791_1_2526 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014)) ec83087_5791_1_5438

omit fit hP hm hL in
private theorem ec83087_5791_1_5455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 ec83087_5791_1_1489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2530 ec83087_5791_1_1409 ec83087_5791_1_1489 Bool.true Bool.false ec83087_5791_1_5451

omit fit hP hm hL in
private theorem ec83087_5791_1_5511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  ec83087_5791_1_5455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2530 ec83087_5791_1_1396 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2530 ec83087_5791_1_156 ec83087_5791_1_1693 ec83087_5791_1_822 ec83087_5791_1_1067 (ec83087_5791_1_2527 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014) (ec83087_5791_1_2526 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529) ec83087_5791_1_2424))

omit fit hP hm hL in
private theorem ec83087_5791_1_5528 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_1749 :=
  ec83087_5791_1_701 ec83087_5791_1_2310 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_1064) (ec83087_5791_1_2540 ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2526 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2561 ec83087_5791_1_1693 ec83087_5791_1_1064 (nat_lit 256) (ec83087_5791_1_2527 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529)) (nat_lit 0) ((by decide +kernel)) ec83087_5791_1_5511

omit fit hP hm hL in
private theorem ec83087_5791_1_5551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_861 ec83087_5791_1_1169) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_861 ec83087_5791_1_1169 (ec83087_5791_1_2609 p ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2591 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2605 p ec83087_5791_1_1693 ec83087_5791_1_1067 (nat_lit 256) (ec83087_5791_1_2582 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p))) ec83087_5791_1_5528

omit fit hP hm hL in
private theorem ec83087_5791_1_5563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) ec83087_5791_1_1486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1442 ec83087_5791_1_1486 Bool.true Bool.false (ec83087_5791_1_5551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5563 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1399 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1693 (ec83087_5791_1_410 p) ec83087_5791_1_1064 ec83087_5791_1_760 (ec83087_5791_1_2591 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)) (ec83087_5791_1_2582 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)) (ec83087_5791_1_5138 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_458 (ec83087_5791_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_701 (ec83087_5791_1_2380 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_822) (ec83087_5791_1_2605 p ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2582 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2609 p (ec83087_5791_1_410 p) ec83087_5791_1_822 (nat_lit 256) (ec83087_5791_1_2591 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_850 ec83087_5791_1_1144) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_850 ec83087_5791_1_1144 (ec83087_5791_1_2290 p ec83087_5791_1_280 ec83087_5791_1_548 (nat_lit 5865) (ec83087_5791_1_2269 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2293 p (ec83087_5791_1_410 p) ec83087_5791_1_990 (nat_lit 256) (ec83087_5791_1_2280 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_5657 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_5791_1_1466) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2294 p ec83087_5791_1_1466 Bool.true (nat_lit 299) (ec83087_5791_1_5678 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) ec83087_5791_1_1523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_1532 ec83087_5791_1_1523 Bool.true Bool.false (ec83087_5791_1_5682 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5686 p (ec83087_5791_1_2294 p ec83087_5791_1_1458 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2281 p) (ec83087_5791_1_538 p) (ec83087_5791_1_1379 p) ec83087_5791_1_1136 ec83087_5791_1_835 (ec83087_5791_1_2290 p (ec83087_5791_1_410 p) ec83087_5791_1_1052 (nat_lit 300) (ec83087_5791_1_2269 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_2280 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)) (ec83087_5791_1_1191 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_504 (ec83087_5791_1_1435 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) ec83087_5791_1_504 (ec83087_5791_1_1435 p) (Nat.mul (nat_lit 439875) ec83087_5791_1_674) (Nat.mul (nat_lit 64) ec83087_5791_1_804) (ec83087_5791_1_2293 p ec83087_5791_1_280 ec83087_5791_1_674 (nat_lit 439875) (ec83087_5791_1_2280 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2290 p (ec83087_5791_1_1379 p) ec83087_5791_1_804 (nat_lit 64) (ec83087_5791_1_2269 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_5791_1_5705 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add ec83087_5791_1_908 ec83087_5791_1_1123) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2645 p ec83087_5791_1_504 (ec83087_5791_1_1435 p) ec83087_5791_1_908 ec83087_5791_1_1123 (ec83087_5791_1_2631 p ec83087_5791_1_280 ec83087_5791_1_560 (nat_lit 439875) (ec83087_5791_1_2612 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec83087_5791_1_4396 p))) (ec83087_5791_1_2675 p (ec83087_5791_1_1379 p) ec83087_5791_1_1054 (nat_lit 64) (ec83087_5791_1_2619 p ec83087_5791_1_214 (ec83087_5791_1_1379 p) (ec83087_5791_1_1696 p) (ec83087_5791_1_2616 p))) (ec83087_5791_1_5745 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_5791_1_1469) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2625 p ec83087_5791_1_1469 Bool.true (nat_lit 65535) (ec83087_5791_1_5776 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) ec83087_5791_1_1785 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add ec83087_5791_1_1522 ec83087_5791_1_1785) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2618 p) ec83087_5791_1_1522 ec83087_5791_1_1785 Bool.true Bool.true (ec83087_5791_1_5779 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add ec83087_5791_1_1522 ec83087_5791_1_1785) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5790 p (ec83087_5791_1_2625 p ec83087_5791_1_1736 Bool.true (nat_lit 63) (ec83087_5791_1_2645 p (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) ec83087_5791_1_1126 ec83087_5791_1_1336 (ec83087_5791_1_2631 p (ec83087_5791_1_1379 p) ec83087_5791_1_1030 (nat_lit 65536) (ec83087_5791_1_2612 p ec83087_5791_1_214 (ec83087_5791_1_1379 p) (ec83087_5791_1_1696 p) (ec83087_5791_1_2616 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2618 p) (ec83087_5791_1_1316 p) ec83087_5791_1_451 ec83087_5791_1_927 ec83087_5791_1_768 (ec83087_5791_1_2619 p ec83087_5791_1_115 (ec83087_5791_1_1316 p) ec83087_5791_1_872 (ec83087_5791_1_4053 p)) (ec83087_5791_1_2889 p (nat_lit 1048576) (ec83087_5791_1_4550 p))) (ec83087_5791_1_1703 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (Nat.add ec83087_5791_1_1522 ec83087_5791_1_1785) ec83087_5791_1_514 (ec83087_5791_1_1316 p) (Nat.mul (nat_lit 449383424) ec83087_5791_1_679) (ec83087_5791_1_470 ec83087_5791_1_115) (ec83087_5791_1_2889 p (nat_lit 449383424) (ec83087_5791_1_4550 p)) (ec83087_5791_1_2612 p ec83087_5791_1_115 (ec83087_5791_1_1316 p) ec83087_5791_1_872 (ec83087_5791_1_4053 p)) (nat_lit 63) ((by decide +kernel)) (ec83087_5791_1_5852 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) → @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_622 (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) (ec83087_5791_1_5875 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5876 p (ec83087_5791_1_2480 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_622 (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) (ec83087_5791_1_5880 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5881 p (ec83087_5791_1_2104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.add ec83087_5791_1_885 ec83087_5791_1_1081) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_514 (ec83087_5791_1_363 p) ec83087_5791_1_885 ec83087_5791_1_1081 (ec83087_5791_1_2289 p ec83087_5791_1_280 ec83087_5791_1_656 (nat_lit 449383424) (ec83087_5791_1_2288 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17975337000004)) (ec83087_5791_1_4288 p))) (ec83087_5791_1_2250 p ec83087_5791_1_168 (ec83087_5791_1_363 p) (ec83087_5791_1_1743 p) (ec83087_5791_1_2251 p)) (ec83087_5791_1_5882 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.mul (Nat.succ (nat_lit 9999)) ec83087_5791_1_1413) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_1413 Bool.true (nat_lit 9999) (ec83087_5791_1_5906 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) ec83087_5791_1_1447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.add ec83087_5791_1_1483 ec83087_5791_1_1447) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_1483 ec83087_5791_1_1447 Bool.true Bool.false (ec83087_5791_1_5907 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.add ec83087_5791_1_1483 ec83087_5791_1_1447) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5908 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2282 p) (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_1177 ec83087_5791_1_834 (ec83087_5791_1_2289 p (ec83087_5791_1_363 p) ec83087_5791_1_980 (nat_lit 10000) (ec83087_5791_1_2288 p ec83087_5791_1_168 (ec83087_5791_1_363 p) (ec83087_5791_1_1743 p) (ec83087_5791_1_2251 p))) (ec83087_5791_1_2250 p ec83087_5791_1_38 (ec83087_5791_1_1381 p) ec83087_5791_1_845 (ec83087_5791_1_3876 p)) (ec83087_5791_1_1189 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_5949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_494 (ec83087_5791_1_1381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (Nat.add ec83087_5791_1_1483 ec83087_5791_1_1447) ec83087_5791_1_494 (ec83087_5791_1_1381 p) (Nat.mul (nat_lit 4493834240000) ec83087_5791_1_539) (ec83087_5791_1_449 ec83087_5791_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_280 ec83087_5791_1_539 (nat_lit 4493834240000) (ec83087_5791_1_2250 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17975337000004)) (ec83087_5791_1_4288 p))) (ec83087_5791_1_2288 p ec83087_5791_1_38 (ec83087_5791_1_1381 p) ec83087_5791_1_845 (ec83087_5791_1_3876 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5930 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2606 p) (Nat.add ec83087_5791_1_848 ec83087_5791_1_1085) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2647 p ec83087_5791_1_494 (ec83087_5791_1_1381 p) ec83087_5791_1_848 ec83087_5791_1_1085 (ec83087_5791_1_2644 p ec83087_5791_1_280 ec83087_5791_1_555 (nat_lit 4493834240000) (ec83087_5791_1_2611 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1178031683010822148)) (ec83087_5791_1_4397 p))) (ec83087_5791_1_2614 p ec83087_5791_1_234 (ec83087_5791_1_1381 p) (ec83087_5791_1_1701 p) (ec83087_5791_1_2615 p)) (ec83087_5791_1_5949 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2606 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_5791_1_1395) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2606 p) ec83087_5791_1_1395 Bool.true (nat_lit 65535) (ec83087_5791_1_5975 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2606 p) ec83087_5791_1_1734 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2606 p) (Nat.add ec83087_5791_1_1491 ec83087_5791_1_1734) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2606 p) ec83087_5791_1_1491 ec83087_5791_1_1734 Bool.true Bool.true (ec83087_5791_1_5978 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_997 ec83087_5791_1_1234) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2965 p ec83087_5791_1_494 (ec83087_5791_1_1381 p) ec83087_5791_1_997 ec83087_5791_1_1234 (ec83087_5791_1_2960 p ec83087_5791_1_280 ec83087_5791_1_852 (nat_lit 4493834240000) (ec83087_5791_1_2919 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 179753369602640)) (ec83087_5791_1_4672 p))) (ec83087_5791_1_2931 p ec83087_5791_1_319 (ec83087_5791_1_1381 p) ec83087_5791_1_2018 (ec83087_5791_1_2918 p)) (ec83087_5791_1_5949 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_5791_1_1564) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2954 p ec83087_5791_1_1564 Bool.true (nat_lit 9) (ec83087_5791_1_5983 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) ec83087_5791_1_1185 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_1610 ec83087_5791_1_1185) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2962 p ec83087_5791_1_1610 ec83087_5791_1_1185 Bool.true Bool.true (ec83087_5791_1_5991 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_1610 ec83087_5791_1_1185) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5995 p (ec83087_5791_1_2954 p ec83087_5791_1_970 Bool.true (nat_lit 44938342399551) (ec83087_5791_1_2965 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_856 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2929 p)) (ec83087_5791_1_4743 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_5791_1_6043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2606 p) (Nat.add ec83087_5791_1_1491 ec83087_5791_1_1734) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5982 p (ec83087_5791_1_2647 p (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) ec83087_5791_1_1142 ec83087_5791_1_1366 (ec83087_5791_1_2644 p (ec83087_5791_1_1381 p) ec83087_5791_1_1077 (nat_lit 65536) (ec83087_5791_1_2611 p ec83087_5791_1_234 (ec83087_5791_1_1381 p) (ec83087_5791_1_1701 p) (ec83087_5791_1_2615 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2606 p) (ec83087_5791_1_1315 p) ec83087_5791_1_451 ec83087_5791_1_859 ec83087_5791_1_867 (ec83087_5791_1_2614 p ec83087_5791_1_116 (ec83087_5791_1_1315 p) ec83087_5791_1_828 (ec83087_5791_1_4052 p)) (ec83087_5791_1_2886 p (nat_lit 1048576) (ec83087_5791_1_4548 p))) (ec83087_5791_1_1705 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_460 (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1178031683010822148) ec83087_5791_1_325 (ec83087_5791_1_2390 p) (Nat.add ec83087_5791_1_1491 ec83087_5791_1_1734) ec83087_5791_1_460 (ec83087_5791_1_1315 p) (Nat.mul (nat_lit 294507920751591424) ec83087_5791_1_632) (ec83087_5791_1_489 ec83087_5791_1_116) (ec83087_5791_1_2886 p (nat_lit 294507920751591424) (ec83087_5791_1_4548 p)) (ec83087_5791_1_2611 p ec83087_5791_1_116 (ec83087_5791_1_1315 p) ec83087_5791_1_828 (ec83087_5791_1_4052 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6043 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) → @LT.lt Real Real.instLT ec83087_5791_1_460 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_648 (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) (ec83087_5791_1_6075 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_460 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6079 p (ec83087_5791_1_2481 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → @LT.lt Real Real.instLT ec83087_5791_1_460 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_648 (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) (ec83087_5791_1_6089 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_460 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6090 p (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2131 p) (Nat.add ec83087_5791_1_917 ec83087_5791_1_988) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2131 p) ec83087_5791_1_460 (ec83087_5791_1_157 p) ec83087_5791_1_917 ec83087_5791_1_988 (ec83087_5791_1_2178 p ec83087_5791_1_280 ec83087_5791_1_544 (nat_lit 294507920751591424) (ec83087_5791_1_2144 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1178031683006365700004)) (ec83087_5791_1_4192 p))) (ec83087_5791_1_2126 p ec83087_5791_1_237 (ec83087_5791_1_157 p) (ec83087_5791_1_1666 p) (ec83087_5791_1_2120 p)) (ec83087_5791_1_6093 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6119 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2131 p) (Nat.mul (Nat.succ (nat_lit 999)) ec83087_5791_1_1411) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2131 p) ec83087_5791_1_1411 Bool.true (nat_lit 999) (ec83087_5791_1_6112 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2131 p) ec83087_5791_1_1451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2131 p) (Nat.add ec83087_5791_1_1479 ec83087_5791_1_1451) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2131 p) ec83087_5791_1_1479 ec83087_5791_1_1451 Bool.true Bool.false (ec83087_5791_1_6119 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2131 p) (Nat.add ec83087_5791_1_1479 ec83087_5791_1_1451) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6122 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2131 p) (ec83087_5791_1_273 p) (ec83087_5791_1_1304 p) ec83087_5791_1_1152 ec83087_5791_1_858 (ec83087_5791_1_2178 p (ec83087_5791_1_157 p) ec83087_5791_1_1038 (nat_lit 1000) (ec83087_5791_1_2144 p ec83087_5791_1_237 (ec83087_5791_1_157 p) (ec83087_5791_1_1666 p) (ec83087_5791_1_2120 p))) (ec83087_5791_1_2126 p ec83087_5791_1_34 (ec83087_5791_1_1304 p) ec83087_5791_1_738 (ec83087_5791_1_3762 p)) (ec83087_5791_1_1109 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_476 (ec83087_5791_1_1304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1178031683006365700004) ec83087_5791_1_427 (ec83087_5791_1_1918 p) (Nat.add ec83087_5791_1_1479 ec83087_5791_1_1451) ec83087_5791_1_476 (ec83087_5791_1_1304 p) (Nat.mul (nat_lit 294507920751591424000) ec83087_5791_1_704) (ec83087_5791_1_496 ec83087_5791_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2131 p) ec83087_5791_1_280 ec83087_5791_1_704 (nat_lit 294507920751591424000) (ec83087_5791_1_2126 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1178031683006365700004)) (ec83087_5791_1_4192 p))) (ec83087_5791_1_2144 p ec83087_5791_1_34 (ec83087_5791_1_1304 p) ec83087_5791_1_738 (ec83087_5791_1_3762 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6143 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) → @LT.lt Real Real.instLT ec83087_5791_1_476 (ec83087_5791_1_152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_476 (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) (ec83087_5791_1_6163 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_476 (ec83087_5791_1_152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6164 p (ec83087_5791_1_2028 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_2032 ec83087_5791_1_1978) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2962 p ec83087_5791_1_2032 ec83087_5791_1_1978 Bool.true Bool.true (ec83087_5791_1_2962 p ec83087_5791_1_1236 ec83087_5791_1_1612 Bool.false Bool.true (ec83087_5791_1_2954 p ec83087_5791_1_1174 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2929 p) ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1066 (nat_lit 0) (ec83087_5791_1_2919 p ec83087_5791_1_101 ec83087_5791_1_465 ec83087_5791_1_745 (ec83087_5791_1_4541 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2929 p)) ec83087_5791_1_956)) (ec83087_5791_1_2954 p ec83087_5791_1_1556 Bool.true (nat_lit 63) (ec83087_5791_1_2965 p ec83087_5791_1_1324 ec83087_5791_1_461 ec83087_5791_1_1210 ec83087_5791_1_1001 (ec83087_5791_1_2960 p ec83087_5791_1_1289 ec83087_5791_1_1146 (nat_lit 10) (ec83087_5791_1_2919 p ec83087_5791_1_185 ec83087_5791_1_1289 ec83087_5791_1_1384 (ec83087_5791_1_4272 p))) (ec83087_5791_1_2939 p ec83087_5791_1_280 ec83087_5791_1_856 (nat_lit 7) (ec83087_5791_1_4743 p)) ec83087_5791_1_4927))) (ec83087_5791_1_6040 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2112 p) (Nat.add ec83087_5791_1_761 ec83087_5791_1_1025) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2112 p) ec83087_5791_1_476 (ec83087_5791_1_152 p) ec83087_5791_1_761 ec83087_5791_1_1025 (ec83087_5791_1_2179 p ec83087_5791_1_280 ec83087_5791_1_598 (nat_lit 294507920751591424000) (ec83087_5791_1_2143 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3534095049019097088016)) (ec83087_5791_1_4183 p))) (ec83087_5791_1_2133 p ec83087_5791_1_176 (ec83087_5791_1_152 p) (ec83087_5791_1_1668 p) (ec83087_5791_1_2106 p)) (ec83087_5791_1_6166 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2112 p) (Nat.mul (Nat.succ (nat_lit 2)) ec83087_5791_1_1421) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2112 p) ec83087_5791_1_1421 Bool.true (nat_lit 2) (ec83087_5791_1_6194 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2112 p) ec83087_5791_1_1457 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2112 p) (Nat.add ec83087_5791_1_1485 ec83087_5791_1_1457) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2112 p) ec83087_5791_1_1485 ec83087_5791_1_1457 Bool.true Bool.false (ec83087_5791_1_6199 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2112 p) (Nat.add ec83087_5791_1_1485 ec83087_5791_1_1457) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6213 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2112 p) (ec83087_5791_1_308 p) (ec83087_5791_1_1299 p) ec83087_5791_1_1178 ec83087_5791_1_792 (ec83087_5791_1_2179 p (ec83087_5791_1_152 p) ec83087_5791_1_996 (nat_lit 3) (ec83087_5791_1_2143 p ec83087_5791_1_176 (ec83087_5791_1_152 p) (ec83087_5791_1_1668 p) (ec83087_5791_1_2106 p))) (ec83087_5791_1_2133 p ec83087_5791_1_27 (ec83087_5791_1_1299 p) ec83087_5791_1_800 (ec83087_5791_1_3766 p)) (ec83087_5791_1_1104 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_1576 (ec83087_5791_1_1381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (Nat.add ec83087_5791_1_2032 ec83087_5791_1_1978) ec83087_5791_1_1576 (ec83087_5791_1_1381 p) (Nat.add ec83087_5791_1_1062 ec83087_5791_1_1197) (ec83087_5791_1_720 ec83087_5791_1_319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2929 p) ec83087_5791_1_465 ec83087_5791_1_1323 ec83087_5791_1_1062 ec83087_5791_1_1197 (ec83087_5791_1_2931 p ec83087_5791_1_101 ec83087_5791_1_465 ec83087_5791_1_745 (ec83087_5791_1_4541 p)) (ec83087_5791_1_2939 p ec83087_5791_1_1289 ec83087_5791_1_1128 (nat_lit 64) (ec83087_5791_1_2931 p ec83087_5791_1_185 ec83087_5791_1_1289 ec83087_5791_1_1384 (ec83087_5791_1_4272 p)))) (ec83087_5791_1_2919 p ec83087_5791_1_319 (ec83087_5791_1_1381 p) ec83087_5791_1_2018 (ec83087_5791_1_2918 p)) (nat_lit 9) ((by decide +kernel)) (ec83087_5791_1_6167 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1315 p) ec83087_5791_1_534 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1315 p) ec83087_5791_1_534) (ec83087_5791_1_1381 p) ec83087_5791_1_1576 (ec83087_5791_1_303 (ec83087_5791_1_1315 p) ec83087_5791_1_280 ((ec83087_5791_1_1183 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1355 p) (ec83087_5791_1_248 p) (ec83087_5791_1_1376 p) (ec83087_5791_1_12 p)))) (ec83087_5791_1_6236 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5791_1_1315 p) ec83087_5791_1_534 (ec83087_5791_1_6242 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_661 (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) (ec83087_5791_1_6243 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6247 p (ec83087_5791_1_2481 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_477 (ec83087_5791_1_1299 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 3534095049019097088016) ec83087_5791_1_313 (ec83087_5791_1_1923 p) (Nat.add ec83087_5791_1_1485 ec83087_5791_1_1457) ec83087_5791_1_477 (ec83087_5791_1_1299 p) (Nat.mul (nat_lit 883523762254774272000) ec83087_5791_1_652) (ec83087_5791_1_459 ec83087_5791_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2112 p) ec83087_5791_1_280 ec83087_5791_1_652 (nat_lit 883523762254774272000) (ec83087_5791_1_2133 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3534095049019097088016)) (ec83087_5791_1_4183 p))) (ec83087_5791_1_2143 p ec83087_5791_1_27 (ec83087_5791_1_1299 p) ec83087_5791_1_800 (ec83087_5791_1_3766 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6226 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_661 (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) (ec83087_5791_1_6257 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1299 p) (ec83087_5791_1_362 p) → @LT.lt Real Real.instLT ec83087_5791_1_477 (ec83087_5791_1_362 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_477 (ec83087_5791_1_1299 p) (ec83087_5791_1_362 p) (ec83087_5791_1_6259 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6260 p (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_477 (ec83087_5791_1_362 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6261 p (ec83087_5791_1_3759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2149 p) (Nat.add ec83087_5791_1_931 ec83087_5791_1_826) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2149 p) ec83087_5791_1_534 (ec83087_5791_1_157 p) ec83087_5791_1_931 ec83087_5791_1_826 (ec83087_5791_1_2169 p ec83087_5791_1_280 ec83087_5791_1_559 (nat_lit 18446744073709551616) (ec83087_5791_1_2114 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11068046444225730970204)) (ec83087_5791_1_4107 p))) (ec83087_5791_1_2141 p ec83087_5791_1_45 (ec83087_5791_1_157 p) ec83087_5791_1_843 (ec83087_5791_1_3775 p)) (ec83087_5791_1_6262 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2149 p) (Nat.mul (Nat.succ (nat_lit 149)) ec83087_5791_1_1371) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2149 p) ec83087_5791_1_1371 Bool.true (nat_lit 149) (ec83087_5791_1_6283 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2149 p) ec83087_5791_1_1459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2149 p) (Nat.add ec83087_5791_1_1432 ec83087_5791_1_1459) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2149 p) ec83087_5791_1_1432 ec83087_5791_1_1459 Bool.true Bool.false (ec83087_5791_1_6285 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2149 p) (Nat.add ec83087_5791_1_1432 ec83087_5791_1_1459) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6291 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2149 p) (ec83087_5791_1_282 p) (ec83087_5791_1_1308 p) ec83087_5791_1_993 ec83087_5791_1_1021 (ec83087_5791_1_2169 p (ec83087_5791_1_157 p) ec83087_5791_1_779 (nat_lit 150) (ec83087_5791_1_2114 p ec83087_5791_1_45 (ec83087_5791_1_157 p) ec83087_5791_1_843 (ec83087_5791_1_3775 p))) (ec83087_5791_1_2141 p ec83087_5791_1_242 (ec83087_5791_1_1308 p) (ec83087_5791_1_1282 p) (ec83087_5791_1_2132 p)) (ec83087_5791_1_1103 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add ec83087_5791_1_986 ec83087_5791_1_1026) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3076 p ec83087_5791_1_477 (ec83087_5791_1_362 p) ec83087_5791_1_986 ec83087_5791_1_1026 (ec83087_5791_1_3299 p (nat_lit 883523762254774272000) (ec83087_5791_1_4782 p)) (ec83087_5791_1_3050 p ec83087_5791_1_118 (ec83087_5791_1_362 p) ec83087_5791_1_891 (ec83087_5791_1_4607 p)) (ec83087_5791_1_6272 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) ec83087_5791_1_2636 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add ec83087_5791_1_1453 ec83087_5791_1_2636) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3064 p ec83087_5791_1_1453 ec83087_5791_1_2636 Bool.true Bool.true (ec83087_5791_1_6331 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_531 (ec83087_5791_1_1308 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 11068046444225730970204) ec83087_5791_1_345 (ec83087_5791_1_1916 p) (Nat.add ec83087_5791_1_1432 ec83087_5791_1_1459) ec83087_5791_1_531 (ec83087_5791_1_1308 p) (Nat.mul (nat_lit 2767011611056432742400) ec83087_5791_1_657) (ec83087_5791_1_439 ec83087_5791_1_242) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2149 p) ec83087_5791_1_280 ec83087_5791_1_657 (nat_lit 2767011611056432742400) (ec83087_5791_1_2141 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11068046444225730970204)) (ec83087_5791_1_4107 p))) (ec83087_5791_1_2114 p ec83087_5791_1_242 (ec83087_5791_1_1308 p) (ec83087_5791_1_1282 p) (ec83087_5791_1_2132 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6317 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add ec83087_5791_1_1010 ec83087_5791_1_1224) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3076 p ec83087_5791_1_531 (ec83087_5791_1_1308 p) ec83087_5791_1_1010 ec83087_5791_1_1224 (ec83087_5791_1_3299 p (nat_lit 2767011611056432742400) (ec83087_5791_1_4782 p)) (ec83087_5791_1_3050 p ec83087_5791_1_398 (ec83087_5791_1_1308 p) (ec83087_5791_1_2272 p) (ec83087_5791_1_3052 p)) (ec83087_5791_1_6345 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) ec83087_5791_1_1909 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add ec83087_5791_1_1537 ec83087_5791_1_1909) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3064 p ec83087_5791_1_1537 ec83087_5791_1_1909 Bool.true Bool.false (ec83087_5791_1_6391 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add ec83087_5791_1_1537 ec83087_5791_1_1909) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6395 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_3053 p) (ec83087_5791_1_1501 p) (ec83087_5791_1_1601 p) ec83087_5791_1_1538 ec83087_5791_1_1124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3053 p) (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p) ec83087_5791_1_1005 ec83087_5791_1_1200 (ec83087_5791_1_3044 p ec83087_5791_1_118 (ec83087_5791_1_362 p) ec83087_5791_1_891 (ec83087_5791_1_4607 p)) (ec83087_5791_1_3044 p ec83087_5791_1_398 (ec83087_5791_1_1308 p) (ec83087_5791_1_2272 p) (ec83087_5791_1_3052 p))) (ec83087_5791_1_3050 p ec83087_5791_1_173 (ec83087_5791_1_1601 p) (ec83087_5791_1_1351 p) (ec83087_5791_1_4332 p)) (ec83087_5791_1_4306 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_7216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3053 p) (Nat.add ec83087_5791_1_1453 ec83087_5791_1_2636) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6335 p (ec83087_5791_1_6474 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_478 (ec83087_5791_1_1601 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 14602141493244828057612) ec83087_5791_1_568 (ec83087_5791_1_2872 p) (Nat.add ec83087_5791_1_1453 ec83087_5791_1_2636) ec83087_5791_1_478 (ec83087_5791_1_1601 p) (Nat.mul (nat_lit 3650535373311207014400) ec83087_5791_1_841) (ec83087_5791_1_730 ec83087_5791_1_173) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_3053 p) ec83087_5791_1_280 ec83087_5791_1_841 (nat_lit 3650535373311207014400) (ec83087_5791_1_3050 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14602141493244828057612)) (ec83087_5791_1_4720 p))) (ec83087_5791_1_3044 p ec83087_5791_1_173 (ec83087_5791_1_1601 p) (ec83087_5791_1_1351 p) (ec83087_5791_1_4332 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_7216 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2914 p) (Nat.add ec83087_5791_1_915 ec83087_5791_1_813) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2967 p ec83087_5791_1_478 (ec83087_5791_1_1601 p) ec83087_5791_1_915 ec83087_5791_1_813 (ec83087_5791_1_2958 p ec83087_5791_1_280 ec83087_5791_1_547 (nat_lit 3650535373311207014400) (ec83087_5791_1_2926 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956965944901293051583135748)) (ec83087_5791_1_4538 p))) (ec83087_5791_1_2937 p ec83087_5791_1_75 (ec83087_5791_1_1601 p) ec83087_5791_1_790 (ec83087_5791_1_4277 p)) (ec83087_5791_1_7238 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2914 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_5791_1_1347) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2914 p) ec83087_5791_1_1347 Bool.true (nat_lit 65535) (ec83087_5791_1_7255 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2914 p) ec83087_5791_1_1706 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2914 p) (Nat.add ec83087_5791_1_1433 ec83087_5791_1_1706) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2914 p) ec83087_5791_1_1433 ec83087_5791_1_1706 Bool.true Bool.true (ec83087_5791_1_7256 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2914 p) (Nat.add ec83087_5791_1_1433 ec83087_5791_1_1706) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_7257 p (ec83087_5791_1_2967 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_1601 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1534 p) ec83087_5791_1_451) ec83087_5791_1_1012 ec83087_5791_1_1394 (ec83087_5791_1_2958 p (ec83087_5791_1_1601 p) ec83087_5791_1_921 (nat_lit 65536) (ec83087_5791_1_2926 p ec83087_5791_1_75 (ec83087_5791_1_1601 p) ec83087_5791_1_790 (ec83087_5791_1_4277 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2914 p) (ec83087_5791_1_1534 p) ec83087_5791_1_451 ec83087_5791_1_977 ec83087_5791_1_870 (ec83087_5791_1_2937 p ec83087_5791_1_192 (ec83087_5791_1_1534 p) (ec83087_5791_1_1939 p) (ec83087_5791_1_2915 p)) (ec83087_5791_1_3176 p (nat_lit 1048576) (ec83087_5791_1_4647 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1534 p)).2.1 (ec83087_5791_1_1812 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_7296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_502 (ec83087_5791_1_1534 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 956965944901293051583135748) ec83087_5791_1_372 (ec83087_5791_1_2781 p) (Nat.add ec83087_5791_1_1433 ec83087_5791_1_1706) ec83087_5791_1_502 (ec83087_5791_1_1534 p) (Nat.mul (nat_lit 239241486225323262894669824) ec83087_5791_1_694) (ec83087_5791_1_498 ec83087_5791_1_192) (ec83087_5791_1_3176 p (nat_lit 239241486225323262894669824) (ec83087_5791_1_4647 p)) (ec83087_5791_1_2926 p ec83087_5791_1_192 (ec83087_5791_1_1534 p) (ec83087_5791_1_1939 p) (ec83087_5791_1_2915 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_7284 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3269 p m ν ℓ) (Nat.add ec83087_5791_1_778 ec83087_5791_1_1046) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3269 p m ν ℓ) ec83087_5791_1_502 (ec83087_5791_1_1534 p) ec83087_5791_1_778 ec83087_5791_1_1046 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3269 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_585 (nat_lit 239241486225323262894669824) (ec83087_5791_1_3265 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956965944901293051578679332)) (ec83087_5791_1_4673 p m ν ℓ))) (ec83087_5791_1_3259 p m ν ℓ ec83087_5791_1_252 (ec83087_5791_1_1534 p) (ec83087_5791_1_2508 p m ν ℓ) (ec83087_5791_1_3263 p m ν ℓ)) (ec83087_5791_1_7296 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3269 p m ν ℓ) ec83087_5791_1_1475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3269 p m ν ℓ) (Nat.add ec83087_5791_1_1397 ec83087_5791_1_1475) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3269 p m ν ℓ) ec83087_5791_1_1397 ec83087_5791_1_1475 Bool.true Bool.false (ec83087_5791_1_7317 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) ec83087_5791_1_252 (ec83087_5791_1_2508 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_4414 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_4843 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3582 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_29 ec83087_5791_1_838 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3906 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2319 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2351 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2301 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2304 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_2328 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_219 (ec83087_5791_1_2429 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_4473 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3432 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3406 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3614 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_230 (ec83087_5791_1_2471 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_4539 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3576 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3601 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3589 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8873 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3265 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8884 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_663 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3771 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2081 p m ν ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2081 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5364 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_4797 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3259 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_1970 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3402 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8903 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3288 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_8908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3592 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8837 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8908 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8838 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_219 (ec83087_5791_1_2429 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8849 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8863 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2319 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8829 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8899 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8900 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8873 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8855 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9050 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_29 ec83087_5791_1_838 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8821 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9051 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8840 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8815 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8903 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) ec83087_5791_1_252 (ec83087_5791_1_2508 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8803 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2081 p m ν ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2081 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8886 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8872 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8893 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3576 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8870 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8804 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8889 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8865 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_663 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8884 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_230 (ec83087_5791_1_2471 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8867 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9075 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3269 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9053 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_663 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9083 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_29 ec83087_5791_1_838 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9050 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9006 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9012 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9063 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9074 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2319 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2319 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9023 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9047 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9042 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_219 (ec83087_5791_1_2429 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9019 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9051 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) ec83087_5791_1_252 (ec83087_5791_1_2508 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9055 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9025 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_350 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9072 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9020 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598536) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598536) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598536) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_383 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9035 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532536598528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532536598528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532536598528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_217 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9000 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7839465020631392678532541054980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7839465020631392678532541054980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7839465020631392678532541054980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_350 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9052 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3576 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3576 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9070 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2081 p m ν ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2081 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9057 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) ec83087_5791_1_230 (ec83087_5791_1_2471 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9089 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956965944901293051578679332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956965944901293051578679332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956965944901293051578679332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_365 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_9068 p m ν ℓ

omit fit hP hm hL in
private theorem ec83087_5791_1_9282_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), ec83087_5791_1_1582 p (ec83087_5791_1_9079 p m ν ℓ) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_9208 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (h : ec83087_5791_1_1582 p (ec83087_5791_1_9079 p m ν ℓ)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7839465020631392678532536598528) ec83087_5791_1_217 (ec83087_5791_1_2173 p m ν ℓ) (Nat.add ec83087_5791_1_1248 ec83087_5791_1_948) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_9208 p m ν ℓ) (nat_lit 0) (ec83087_5791_1_264 ec83087_5791_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_9250 p m ν ℓ)) (ec83087_5791_1_9226 p m ν ℓ ec83087_5791_1_29 (ec83087_5791_1_9208 p m ν ℓ) ec83087_5791_1_838 (ec83087_5791_1_9210 p m ν ℓ)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_9250 p m ν ℓ) ec83087_5791_1_1248 ec83087_5791_1_948 Bool.true Bool.true (ec83087_5791_1_9219 p m ν ℓ ec83087_5791_1_516 (ec83087_5791_1_9208 p m ν ℓ) ec83087_5791_1_571 ec83087_5791_1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_9250 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_328 (nat_lit 1959866255157848169633134149631) (ec83087_5791_1_9226 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532536598528)) (ec83087_5791_1_9201 p m ν ℓ))) (ec83087_5791_1_9244 p m ν ℓ ec83087_5791_1_29 (ec83087_5791_1_9208 p m ν ℓ) ec83087_5791_1_838 (ec83087_5791_1_9210 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7839465020631392678532536598536) ec83087_5791_1_383 (ec83087_5791_1_3261 p m ν ℓ) (Nat.add ec83087_5791_1_1373 ec83087_5791_1_1644) ec83087_5791_1_516 (ec83087_5791_1_9208 p m ν ℓ) (Nat.mul (nat_lit 1959866255157848169633134149631) ec83087_5791_1_708) (ec83087_5791_1_509 ec83087_5791_1_219) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_9215 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_708 (nat_lit 1959866255157848169633134149631) (ec83087_5791_1_9213 p m ν ℓ)) (ec83087_5791_1_9220 p m ν ℓ ec83087_5791_1_219 (ec83087_5791_1_9208 p m ν ℓ) (ec83087_5791_1_9275 p m ν ℓ) (ec83087_5791_1_9235 p m ν ℓ)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_9215 p m ν ℓ) ec83087_5791_1_1373 ec83087_5791_1_1644 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_9215 p m ν ℓ) ec83087_5791_1_479 (ec83087_5791_1_9203 p m ν ℓ) ec83087_5791_1_775 ec83087_5791_1_934 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_9215 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_540 (nat_lit 1959866255157848169633134149632) (ec83087_5791_1_9220 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532536598536)) (ec83087_5791_1_4704 p m ν ℓ))) (ec83087_5791_1_9243 p m ν ℓ ec83087_5791_1_88 (ec83087_5791_1_9203 p m ν ℓ) ec83087_5791_1_756 (ec83087_5791_1_9224 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7839465020631392678532541054980) ec83087_5791_1_350 (ec83087_5791_1_3491 p m ν ℓ) (Nat.add ec83087_5791_1_1488 ec83087_5791_1_1729) ec83087_5791_1_479 (ec83087_5791_1_9203 p m ν ℓ) (Nat.mul (nat_lit 1959866255157848169633134149632) ec83087_5791_1_663) (ec83087_5791_1_493 ec83087_5791_1_46) (ec83087_5791_1_9198 p m ν ℓ (nat_lit 1959866255157848169633134149632) (ec83087_5791_1_9232 p m ν ℓ)) (ec83087_5791_1_9255 p m ν ℓ ec83087_5791_1_46 (ec83087_5791_1_9203 p m ν ℓ) ec83087_5791_1_887 (ec83087_5791_1_9277 p m ν ℓ)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_9216 p m ν ℓ) ec83087_5791_1_1488 ec83087_5791_1_1729 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_9216 p m ν ℓ) ec83087_5791_1_1422 Bool.true (nat_lit 65535) (ec83087_5791_1_9261 p m ν ℓ ec83087_5791_1_503 (ec83087_5791_1_9221 p m ν ℓ) ec83087_5791_1_899 ec83087_5791_1_1065 (ec83087_5791_1_9194 p m ν ℓ ec83087_5791_1_280 ec83087_5791_1_594 (nat_lit 29905185778165407861833728) (ec83087_5791_1_9255 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532541054980)) (ec83087_5791_1_4741 p m ν ℓ))) (ec83087_5791_1_9205 p m ν ℓ ec83087_5791_1_230 (ec83087_5791_1_9221 p m ν ℓ) (ec83087_5791_1_9240 p m ν ℓ) (ec83087_5791_1_9212 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 956965944901293051578679332) ec83087_5791_1_365 (ec83087_5791_1_3160 p m ν ℓ) (Nat.add ec83087_5791_1_1397 ec83087_5791_1_1475) ec83087_5791_1_503 (ec83087_5791_1_9221 p m ν ℓ) (Nat.mul (nat_lit 29905185778165407861833728) ec83087_5791_1_665) (ec83087_5791_1_444 ec83087_5791_1_6) (ec83087_5791_1_9196 p m ν ℓ ec83087_5791_1_280 ec83087_5791_1_665 (nat_lit 29905185778165407861833728) (ec83087_5791_1_9279 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956965944901293051578679332)) (ec83087_5791_1_4673 p m ν ℓ))) (ec83087_5791_1_9223 p m ν ℓ ec83087_5791_1_6 (ec83087_5791_1_9221 p m ν ℓ) ec83087_5791_1_844 (ec83087_5791_1_9229 p m ν ℓ)) (nat_lit 7) ((by decide +kernel)) (ec83087_5791_1_7326 p m ν ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3269 p m ν ℓ) (ec83087_5791_1_1534 p) (ec83087_5791_1_9079 p m ν ℓ) ec83087_5791_1_984 ec83087_5791_1_1033 (ec83087_5791_1_9223 p m ν ℓ ec83087_5791_1_252 (ec83087_5791_1_1534 p) (ec83087_5791_1_2508 p m ν ℓ) (ec83087_5791_1_3263 p m ν ℓ)) (ec83087_5791_1_9196 p m ν ℓ (ec83087_5791_1_9221 p m ν ℓ) ec83087_5791_1_888 (nat_lit 8) (ec83087_5791_1_9279 p m ν ℓ ec83087_5791_1_6 (ec83087_5791_1_9221 p m ν ℓ) ec83087_5791_1_844 (ec83087_5791_1_9229 p m ν ℓ))) h))))) (ec83087_5791_1_9261 p m ν ℓ (ec83087_5791_1_9233 p m ν ℓ) (ec83087_5791_1_9238 p m ν ℓ) ec83087_5791_1_1125 ec83087_5791_1_1363 (ec83087_5791_1_9194 p m ν ℓ (ec83087_5791_1_9221 p m ν ℓ) ec83087_5791_1_1080 (nat_lit 65536) (ec83087_5791_1_9255 p m ν ℓ ec83087_5791_1_230 (ec83087_5791_1_9221 p m ν ℓ) (ec83087_5791_1_9240 p m ν ℓ) (ec83087_5791_1_9212 p m ν ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_9216 p m ν ℓ) (ec83087_5791_1_9203 p m ν ℓ) ec83087_5791_1_451 ec83087_5791_1_929 ec83087_5791_1_803 (ec83087_5791_1_9205 p m ν ℓ ec83087_5791_1_46 (ec83087_5791_1_9203 p m ν ℓ) ec83087_5791_1_887 (ec83087_5791_1_9277 p m ν ℓ)) (ec83087_5791_1_9198 p m ν ℓ (nat_lit 1048576) (ec83087_5791_1_9232 p m ν ℓ))) (ec83087_5791_1_9276 p m ν ℓ))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_9215 p m ν ℓ) (ec83087_5791_1_9203 p m ν ℓ) (ec83087_5791_1_9246 p m ν ℓ) ec83087_5791_1_922 ec83087_5791_1_1370 (ec83087_5791_1_9220 p m ν ℓ ec83087_5791_1_88 (ec83087_5791_1_9203 p m ν ℓ) ec83087_5791_1_756 (ec83087_5791_1_9224 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_9215 p m ν ℓ) ec83087_5791_1_280 (ec83087_5791_1_9208 p m ν ℓ) ec83087_5791_1_708 ec83087_5791_1_1013 (ec83087_5791_1_9213 p m ν ℓ) (ec83087_5791_1_9243 p m ν ℓ ec83087_5791_1_219 (ec83087_5791_1_9208 p m ν ℓ) (ec83087_5791_1_9275 p m ν ℓ) (ec83087_5791_1_9235 p m ν ℓ))) (ec83087_5791_1_9230 p m ν ℓ))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_9250 p m ν ℓ) ec83087_5791_1_624 Bool.true (nat_lit 1959866255157848169633134149630) (ec83087_5791_1_9219 p m ν ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_9250 p m ν ℓ)) (ec83087_5791_1_9244 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7839465020631392678532536598528)) (ec83087_5791_1_9201 p m ν ℓ)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9282_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9282_q842_oai
