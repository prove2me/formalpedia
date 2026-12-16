-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5746_1_663_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:36:01.931366+00:00
-- url     : https://prove2.me/submissions/334939d3-8e01-40b0-be8b-824028424c4c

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
import Definitions.hex_c5.hex_6e.Def_OAIQ842AE008
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_e4.hex_e7.Thm_OAI_NumberTheory_ABC_Effective_Params_prime_lo_q842
import Theorems.hex_ab.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe_q842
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
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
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
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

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

omit fit hm hL in
private theorem ec83087_4450_1_155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_4450_1_73 p)

omit fit hm hL in
private theorem ec83087_4450_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_155 p ec83087_4450_1_62 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_4450_1_402 ec83087_4450_1_70) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_4450_1_70) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_4450_1_70) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_4450_1_402 ec83087_4450_1_70 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hm hL in
private theorem ec83087_4450_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_86 ec83087_4450_1_641 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_701 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_704 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_964 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_259 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697

omit fit hm hL in
private theorem ec83087_4450_1_1172 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (Nat.add ec83087_4450_1_310 ec83087_4450_1_411) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (nat_lit 0) (ec83087_4450_1_95 ec83087_4450_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_703) (ec83087_4450_1_701 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_703 ec83087_4450_1_310 ec83087_4450_1_411 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_703 ec83087_4450_1_227 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_703 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_703) (ec83087_4450_1_704 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_4450_1_106) ec83087_4450_1_537 ec83087_4450_1_234 ec83087_4450_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_703 ec83087_4450_1_106 ec83087_4450_1_129 (nat_lit 10000000000) (ec83087_4450_1_701 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964)) (ec83087_4450_1_704 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_4450_1_537 ec83087_4450_1_106 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_4450_1_498)))

omit fit hm hL in
private theorem ec83087_4450_1_1175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_73 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (ec83087_4450_1_73 p) ec83087_4450_1_1172 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hm hL in
private theorem ec83087_4450_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_747 (ec83087_4450_1_1187 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_747 (ec83087_4450_1_549 p) (ec83087_4450_1_1187 p L m ν) (ec83087_4450_1_1193 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_741 (ec83087_4450_1_1185 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_741 (ec83087_4450_1_616 p) (ec83087_4450_1_1185 p L m ν) (ec83087_4450_1_1213 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_735 (ec83087_4450_1_1182 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_735 (ec83087_4450_1_516 p L m ν) (ec83087_4450_1_1182 p L m ν) (ec83087_4450_1_1227 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_733 (ec83087_4450_1_1181 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_733 (ec83087_4450_1_669 p) (ec83087_4450_1_1181 p L m ν) (ec83087_4450_1_1267 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_629 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_723 (ec83087_4450_1_1178 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) ec83087_4450_1_980 → @Eq Real (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) ec83087_4450_1_937 ec83087_4450_1_980 (ec83087_4450_1_1340 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_715 (ec83087_4450_1_1173 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_715 (ec83087_4450_1_861 p) (ec83087_4450_1_1173 p L m ν) (ec83087_4450_1_1341 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_706 (ec83087_4450_1_1170 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_706 (ec83087_4450_1_149 p) (ec83087_4450_1_1170 p L m ν) (ec83087_4450_1_1362 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_699 (ec83087_4450_1_1169 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_699 (ec83087_4450_1_539 p L m ν) (ec83087_4450_1_1169 p L m ν) (ec83087_4450_1_1386 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_687 (ec83087_4450_1_1168 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_687 (ec83087_4450_1_425 p) (ec83087_4450_1_1168 p L m ν) (ec83087_4450_1_1399 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_661 (ec83087_4450_1_1165 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_661 (ec83087_4450_1_44 p) (ec83087_4450_1_1165 p L m ν) (ec83087_4450_1_1414 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_648 (ec83087_4450_1_1161 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_648 (ec83087_4450_1_43 p) (ec83087_4450_1_1161 p L m ν) (ec83087_4450_1_1427 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_634 (ec83087_4450_1_1160 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_634 (ec83087_4450_1_422 p) (ec83087_4450_1_1160 p L m ν) (ec83087_4450_1_1435 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_624 (ec83087_4450_1_1157 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_624 (ec83087_4450_1_430 p) (ec83087_4450_1_1157 p L m ν) (ec83087_4450_1_1445 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_611 (ec83087_4450_1_1155 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_611 (ec83087_4450_1_459 p) (ec83087_4450_1_1155 p L m ν) (ec83087_4450_1_1456 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_604 (ec83087_4450_1_1153 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_604 (ec83087_4450_1_434 p) (ec83087_4450_1_1153 p L m ν) (ec83087_4450_1_1465 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_587 (ec83087_4450_1_1137 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_587 (ec83087_4450_1_467 p) (ec83087_4450_1_1137 p L m ν) (ec83087_4450_1_1474 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_574 (ec83087_4450_1_1129 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_574 (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_1129 p L m ν) (ec83087_4450_1_1479 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_561 (ec83087_4450_1_1126 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_561 (ec83087_4450_1_393 p) (ec83087_4450_1_1126 p L m ν) (ec83087_4450_1_1485 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_541 (ec83087_4450_1_1123 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_541 (ec83087_4450_1_92 ν) (ec83087_4450_1_1123 p L m ν) (ec83087_4450_1_1493 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_532 (ec83087_4450_1_1118 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_532 (ec83087_4450_1_108 m) (ec83087_4450_1_1118 p L m ν) (ec83087_4450_1_1497 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_523 (ec83087_4450_1_1114 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_523 (ec83087_4450_1_383 m ν) (ec83087_4450_1_1114 p L m ν) (ec83087_4450_1_1507 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_508 (ec83087_4450_1_1107 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_508 (ec83087_4450_1_418 p) (ec83087_4450_1_1107 p L m ν) (ec83087_4450_1_1515 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_496 (ec83087_4450_1_1103 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_496 (ec83087_4450_1_351 p L) (ec83087_4450_1_1103 p L m ν) (ec83087_4450_1_1522 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_480 (ec83087_4450_1_1098 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50)) (Nat.mul (nat_lit 256) ec83087_4450_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν ec83087_4450_1_50 ec83087_4450_1_837 (nat_lit 256) (ec83087_4450_1_1536 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_458 (ec83087_4450_1_1086 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_788 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_848 ec83087_4450_1_788 (ec83087_4450_1_1541 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_4450_1_47) (Nat.mul (nat_lit 2) ec83087_4450_1_834) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_47 ec83087_4450_1_834 (nat_lit 2) (ec83087_4450_1_1543 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_444 (ec83087_4450_1_1079 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p) (ec83087_4450_1_1542 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_50 ec83087_4450_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν ec83087_4450_1_121 ec83087_4450_1_50 ec83087_4450_1_839 ec83087_4450_1_840 (ec83087_4450_1_1547 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_421 (ec83087_4450_1_1062 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p) (ec83087_4450_1_1551 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_397 (ec83087_4450_1_1054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_387 (ec83087_4450_1_1023 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_455 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_990 → @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_815 ec83087_4450_1_990 (ec83087_4450_1_1561 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_51 ec83087_4450_1_814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_455 p) ec83087_4450_1_51 ec83087_4450_1_812 ec83087_4450_1_814 (ec83087_4450_1_1567 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_364 (ec83087_4450_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_364 (ec83087_4450_1_645 p) (ec83087_4450_1_969 p) (ec83087_4450_1_1565 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_321 (ec83087_4450_1_953 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_321 (ec83087_4450_1_145 p) (ec83087_4450_1_953 p) (ec83087_4450_1_1573 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_283 (ec83087_4450_1_872 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_283 (ec83087_4450_1_454 p) (ec83087_4450_1_872 p) (ec83087_4450_1_1579 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_245 (ec83087_4450_1_830 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_245 (ec83087_4450_1_153 p) (ec83087_4450_1_830 p) (ec83087_4450_1_1591 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_132 (ec83087_4450_1_720 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_132 (ec83087_4450_1_450 p) (ec83087_4450_1_720 p) (ec83087_4450_1_1596 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_63 ec83087_4450_1_423 (ec83087_4450_1_543 p) (ec83087_4450_1_1606 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) (Nat.mul (nat_lit 406) ec83087_4450_1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_423 ec83087_4450_1_784 (nat_lit 406) (ec83087_4450_1_1615 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1552 p L m ν (ec83087_4450_1_1537 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1572 p L m ν (ec83087_4450_1_1562 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1546 p L m ν (ec83087_4450_1_1623 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1698 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_1715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1354 p L m ν (ec83087_4450_1_1689 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1715 p L m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_4450_1_620 p) (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_4450_1_405 (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))) ((by decide +kernel))).1 ((ec83087_4450_1_373 p).1 (ec83087_4450_1_1175 p)))

omit fit hm hL in
private theorem ec83087_4450_1_1732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1568 p L m ν (ec83087_4450_1_1679 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1732 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_5746_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hP hm hL in
private theorem ec83087_5746_1_11 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 50) (instOfNatNat (nat_lit 50)))) (@Nat.cast Real Real.instNatCast (@Subtype.val Nat (fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.ABC.Effective.Params.prime_lo_q842 p ℓ

omit fit hP hm hL in
private theorem ec83087_5746_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5746_1_9 p).1

omit fit hP hm hL in
private theorem ec83087_5746_1_18 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5746_1_23 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5746_1_9 p).2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_46 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5746_1_24 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5746_1_24 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5746_1_24 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5746_1_24 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5746_1_24 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_24 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5746_1_24 p) → @LE.le Real Real.instLE (ec83087_5746_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5746_1_24 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5746_1_24 p)

omit fit hP hm hL in
private theorem ec83087_5746_1_58 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5746_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5746_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5746_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5746_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5746_1_25 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5746_1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5746_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5746_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5746_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5746_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5746_1_18 p ec83087_5746_1_34 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5746_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5746_1_24 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5746_1_24 p) ec83087_5746_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5746_1_24 p) ec83087_5746_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5746_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5746_1_24 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5746_1_24 p) → @LE.le Real Real.instLE (ec83087_5746_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5746_1_24 p) ec83087_5746_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5746_1_46 p ec83087_5746_1_31 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5746_1_86 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5746_1_85 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5746_1_85 p))) (ec83087_5746_1_85 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5746_1_85 p)

omit fit hP hm hL in
private theorem ec83087_5746_1_89 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5746_1_82 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5746_1_82 p))) (ec83087_5746_1_82 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5746_1_82 p)

omit fit hP hm hL in
private theorem ec83087_5746_1_91 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5746_1_82 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5746_1_89 p).1

omit fit hP hm hL in
private theorem ec83087_5746_1_100 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5746_1_71 ec83087_5746_1_28) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5746_1_28) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5746_1_28) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5746_1_71 ec83087_5746_1_28 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5746_1_131 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122

omit fit hP hm hL in
private theorem ec83087_5746_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122 ec83087_5746_1_32 ec83087_5746_1_122 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122

omit fit hP hm hL in
private theorem ec83087_5746_1_133 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122

omit fit hP hm hL in
private theorem ec83087_5746_1_225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5746_1_25) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5746_1_58 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5746_1_68 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec83087_5746_1_59 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5746_1_87 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5746_1_91 p) (ec83087_5746_1_12 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5746_1_68 p) (ec83087_5746_1_23 p)))

omit fit hP hm hL in
private theorem ec83087_5746_1_242 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122 ec83087_5746_1_3 ec83087_5746_1_53 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122 ec83087_5746_1_3 ec83087_5746_1_108 ec83087_5746_1_53 ec83087_5746_1_132

omit fit hP hm hL in
private theorem ec83087_5746_1_345 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5746_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5746_1_32 ec83087_5746_1_122 (Nat.add ec83087_5746_1_57 ec83087_5746_1_69) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5746_1_108 (nat_lit 0) (ec83087_5746_1_35 ec83087_5746_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5746_1_130) (ec83087_5746_1_133 ec83087_5746_1_3 ec83087_5746_1_108 ec83087_5746_1_53 ec83087_5746_1_132) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5746_1_130 ec83087_5746_1_57 ec83087_5746_1_69 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5746_1_130 ec83087_5746_1_52 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5746_1_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5746_1_36 (nat_lit 0) ec83087_5746_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5746_1_130) (ec83087_5746_1_131 (nat_lit 1) ec83087_5746_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5746_1_242) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5746_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5746_1_36) ec83087_5746_1_108 ec83087_5746_1_50 ec83087_5746_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5746_1_130 ec83087_5746_1_36 ec83087_5746_1_42 (nat_lit 10000000000) (ec83087_5746_1_133 (nat_lit 1) ec83087_5746_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5746_1_242)) (ec83087_5746_1_131 ec83087_5746_1_3 ec83087_5746_1_108 ec83087_5746_1_53 ec83087_5746_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5746_1_108 ec83087_5746_1_36 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5746_1_100)))

omit fit hP hm hL in
private theorem ec83087_5746_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2634217926055930883270312916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2634217926055930883270312916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2634217926055930883270312916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5746_1_348 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_80 ec83087_5746_1_151 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5746_1_80) (Nat.mul n ec83087_5746_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_359 p m ℓ ec83087_5746_1_80 ec83087_5746_1_151

omit fit hP hm hL in
private theorem ec83087_5746_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_135 (ec83087_5746_1_346 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_135 (ec83087_5746_1_109 p) (ec83087_5746_1_346 p m ℓ) (ec83087_5746_1_352 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_129 (ec83087_5746_1_344 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_129 ec83087_5746_1_16 (ec83087_5746_1_344 p m ℓ) (ec83087_5746_1_367 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_40 ec83087_5746_1_19) ec83087_5746_1_227 → @Eq Real ec83087_5746_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_40 ec83087_5746_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_221 ec83087_5746_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_356 p m ℓ ec83087_5746_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_40 ec83087_5746_1_19) ec83087_5746_1_221 ec83087_5746_1_227 (ec83087_5746_1_351 p m ℓ ec83087_5746_1_129 ec83087_5746_1_16 (ec83087_5746_1_344 p m ℓ) (ec83087_5746_1_367 p m ℓ))

omit fit hP hm hL in
private theorem ec83087_5746_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_128 (ec83087_5746_1_342 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_128 (ec83087_5746_1_94 p) (ec83087_5746_1_342 p m ℓ) (ec83087_5746_1_368 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_128 (ec83087_5746_1_94 p) (ec83087_5746_1_342 p m ℓ) (ec83087_5746_1_368 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_128 (ec83087_5746_1_94 p) (ec83087_5746_1_342 p m ℓ) (ec83087_5746_1_368 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5746_1_45 p)) ec83087_5746_1_209 → @Eq Real (ec83087_5746_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5746_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_219 ec83087_5746_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_356 p m ℓ (ec83087_5746_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5746_1_45 p)) ec83087_5746_1_219 ec83087_5746_1_209 (ec83087_5746_1_371 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_16 ec83087_5746_1_220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_94 p) ec83087_5746_1_16) (Nat.add ec83087_5746_1_218 ec83087_5746_1_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_353 p m ℓ (ec83087_5746_1_94 p) ec83087_5746_1_16 ec83087_5746_1_218 ec83087_5746_1_220 (ec83087_5746_1_372 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_126 (ec83087_5746_1_341 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_126 (ec83087_5746_1_123 p) (ec83087_5746_1_341 p m ℓ) (ec83087_5746_1_370 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_126 (ec83087_5746_1_123 p) (ec83087_5746_1_341 p m ℓ) (ec83087_5746_1_370 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_126) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_126 (ec83087_5746_1_123 p) (ec83087_5746_1_341 p m ℓ) (ec83087_5746_1_370 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_124 (ec83087_5746_1_339 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_124 (ec83087_5746_1_44 p) (ec83087_5746_1_339 p m ℓ) (ec83087_5746_1_375 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_44 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_124 (ec83087_5746_1_44 p) (ec83087_5746_1_339 p m ℓ) (ec83087_5746_1_375 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_44 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_124 (ec83087_5746_1_44 p) (ec83087_5746_1_339 p m ℓ) (ec83087_5746_1_375 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5746_1_44 p))) (Nat.mul (nat_lit 10000) ec83087_5746_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ (ec83087_5746_1_44 p) ec83087_5746_1_212 (nat_lit 10000) (ec83087_5746_1_380 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_121 (ec83087_5746_1_95 p) (ec83087_5746_1_338 p m ℓ) (ec83087_5746_1_378 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_121 (ec83087_5746_1_95 p) (ec83087_5746_1_338 p m ℓ) (ec83087_5746_1_378 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_121 (ec83087_5746_1_338 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_121 (ec83087_5746_1_95 p) (ec83087_5746_1_338 p m ℓ) (ec83087_5746_1_378 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_95 p) ec83087_5746_1_211 → @Eq Real (ec83087_5746_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5746_1_44 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_215 ec83087_5746_1_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5746_1_44 p)) (ec83087_5746_1_95 p) ec83087_5746_1_215 ec83087_5746_1_211 (ec83087_5746_1_381 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_94 p) ec83087_5746_1_16) (Nat.add ec83087_5746_1_218 ec83087_5746_1_220) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_374 p m ℓ (ec83087_5746_1_349 p m ℓ ec83087_5746_1_129 ec83087_5746_1_16 (ec83087_5746_1_344 p m ℓ) (ec83087_5746_1_367 p m ℓ))

omit fit hP hm hL in
private theorem ec83087_5746_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_95 p))) (Nat.mul (nat_lit 65536) ec83087_5746_1_208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ (ec83087_5746_1_95 p) ec83087_5746_1_208 (nat_lit 65536) (ec83087_5746_1_383 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_118 (ec83087_5746_1_337 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_118 (ec83087_5746_1_45 p) (ec83087_5746_1_337 p m ℓ) (ec83087_5746_1_384 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_118 (ec83087_5746_1_45 p) (ec83087_5746_1_337 p m ℓ) (ec83087_5746_1_384 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_118 (ec83087_5746_1_45 p) (ec83087_5746_1_337 p m ℓ) (ec83087_5746_1_384 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5746_1_109 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_224 ec83087_5746_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5746_1_109 p)) (ec83087_5746_1_123 p) ec83087_5746_1_224 ec83087_5746_1_217 (ec83087_5746_1_358 p m ℓ (ec83087_5746_1_109 p) ec83087_5746_1_223 (nat_lit 2) (ec83087_5746_1_351 p m ℓ ec83087_5746_1_135 (ec83087_5746_1_109 p) (ec83087_5746_1_346 p m ℓ) (ec83087_5746_1_352 p m ℓ))) (ec83087_5746_1_376 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_224 ec83087_5746_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_391 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5746_1_105 p) ec83087_5746_1_31 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_82 p) ec83087_5746_1_48) ec83087_5746_1_239 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_82 p) ec83087_5746_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_213 ec83087_5746_1_239) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_360 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_82 p) ec83087_5746_1_48) ec83087_5746_1_213 ec83087_5746_1_239 (ec83087_5746_1_387 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5746_1_45 p))) (Nat.mul (nat_lit 300) ec83087_5746_1_207) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ (ec83087_5746_1_45 p) ec83087_5746_1_207 (nat_lit 300) (ec83087_5746_1_389 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5746_1_45 p)) (Nat.mul (nat_lit 2) ec83087_5746_1_205) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_359 p m ℓ (ec83087_5746_1_45 p) ec83087_5746_1_205 (nat_lit 2) (ec83087_5746_1_390 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5746_1_286) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_286 Bool.false (nat_lit 12799) (ec83087_5746_1_392 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_116 (ec83087_5746_1_336 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_116 (ec83087_5746_1_92 p) (ec83087_5746_1_336 p m ℓ) (ec83087_5746_1_388 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_116 (ec83087_5746_1_92 p) (ec83087_5746_1_336 p m ℓ) (ec83087_5746_1_388 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_116 (ec83087_5746_1_92 p) (ec83087_5746_1_336 p m ℓ) (ec83087_5746_1_388 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_92 p) ec83087_5746_1_202 → @Eq Real (ec83087_5746_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5746_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_210 ec83087_5746_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5746_1_45 p)) (ec83087_5746_1_92 p) ec83087_5746_1_210 ec83087_5746_1_202 (ec83087_5746_1_394 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_287 ec83087_5746_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_287 ec83087_5746_1_291 Bool.false Bool.false (ec83087_5746_1_396 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_92 p))) (Nat.mul (nat_lit 65536) ec83087_5746_1_204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ (ec83087_5746_1_92 p) ec83087_5746_1_204 (nat_lit 65536) (ec83087_5746_1_399 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_115 (ec83087_5746_1_79 p) (ec83087_5746_1_334 p m ℓ) (ec83087_5746_1_397 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_115 (ec83087_5746_1_334 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_115 (ec83087_5746_1_79 p) (ec83087_5746_1_334 p m ℓ) (ec83087_5746_1_397 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_115 (ec83087_5746_1_79 p) (ec83087_5746_1_334 p m ℓ) (ec83087_5746_1_397 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_85 p) ec83087_5746_1_48) ec83087_5746_1_236 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_85 p) ec83087_5746_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_206 ec83087_5746_1_236) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_360 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_85 p) ec83087_5746_1_48) ec83087_5746_1_206 ec83087_5746_1_236 (ec83087_5746_1_402 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_84 p ℓ) ec83087_5746_1_166 → @LE.le Real Real.instLE (ec83087_5746_1_79 p) (ec83087_5746_1_84 p ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_200 ec83087_5746_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_357 p m ℓ (ec83087_5746_1_79 p) (ec83087_5746_1_84 p ℓ) ec83087_5746_1_200 ec83087_5746_1_166 (ec83087_5746_1_405 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_114 (ec83087_5746_1_331 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_114 (ec83087_5746_1_127 p) (ec83087_5746_1_331 p m ℓ) (ec83087_5746_1_404 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_127 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_114 (ec83087_5746_1_127 p) (ec83087_5746_1_331 p m ℓ) (ec83087_5746_1_404 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_114) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_114 (ec83087_5746_1_127 p) (ec83087_5746_1_331 p m ℓ) (ec83087_5746_1_404 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_123 p)) ec83087_5746_1_216 → @Eq Real (ec83087_5746_1_127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_123 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_198 ec83087_5746_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_356 p m ℓ (ec83087_5746_1_127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_123 p)) ec83087_5746_1_198 ec83087_5746_1_216 (ec83087_5746_1_409 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_113 (ec83087_5746_1_119 p) (ec83087_5746_1_329 p m ℓ) (ec83087_5746_1_408 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_119 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_113 (ec83087_5746_1_119 p) (ec83087_5746_1_329 p m ℓ) (ec83087_5746_1_408 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_113 (ec83087_5746_1_329 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_113 (ec83087_5746_1_119 p) (ec83087_5746_1_329 p m ℓ) (ec83087_5746_1_408 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_127 p) ec83087_5746_1_197 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_119 p) (ec83087_5746_1_127 p)) (Nat.add ec83087_5746_1_196 ec83087_5746_1_197) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_353 p m ℓ (ec83087_5746_1_119 p) (ec83087_5746_1_127 p) ec83087_5746_1_196 ec83087_5746_1_197 (ec83087_5746_1_412 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_94 p) ec83087_5746_1_16) ec83087_5746_1_284 → @Eq Real (ec83087_5746_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_94 p) ec83087_5746_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_195 ec83087_5746_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_356 p m ℓ (ec83087_5746_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_94 p) ec83087_5746_1_16) ec83087_5746_1_195 ec83087_5746_1_284 (ec83087_5746_1_413 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_112 (ec83087_5746_1_203 p) (ec83087_5746_1_325 p m ℓ) (ec83087_5746_1_414 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_112 (ec83087_5746_1_325 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_112 (ec83087_5746_1_203 p) (ec83087_5746_1_325 p m ℓ) (ec83087_5746_1_414 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_203 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_112 (ec83087_5746_1_203 p) (ec83087_5746_1_325 p m ℓ) (ec83087_5746_1_414 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_5746_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_219 ec83087_5746_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_373 p m ℓ (ec83087_5746_1_395 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_219 ec83087_5746_1_209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_420 p m ℓ (ec83087_5746_1_63 p).2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_119 p) (ec83087_5746_1_127 p)) ec83087_5746_1_273 → @Eq Real (ec83087_5746_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_119 p) (ec83087_5746_1_127 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_194 ec83087_5746_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_356 p m ℓ (ec83087_5746_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_119 p) (ec83087_5746_1_127 p)) ec83087_5746_1_194 ec83087_5746_1_273 (ec83087_5746_1_419 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_110 (ec83087_5746_1_323 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_110 (ec83087_5746_1_20 p) (ec83087_5746_1_323 p m ℓ) (ec83087_5746_1_418 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_20 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_110 (ec83087_5746_1_20 p) (ec83087_5746_1_323 p m ℓ) (ec83087_5746_1_418 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_110) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_110 (ec83087_5746_1_20 p) (ec83087_5746_1_323 p m ℓ) (ec83087_5746_1_418 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5746_1_281) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_281 Bool.false (nat_lit 12799) (ec83087_5746_1_421 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_5746_1_20 p))) (Nat.mul (nat_lit 50) ec83087_5746_1_188) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ (ec83087_5746_1_20 p) ec83087_5746_1_188 (nat_lit 50) (ec83087_5746_1_425 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_14 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_106 (ec83087_5746_1_14 p) (ec83087_5746_1_322 p m ℓ) (ec83087_5746_1_423 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_106 (ec83087_5746_1_322 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_106 (ec83087_5746_1_14 p) (ec83087_5746_1_322 p m ℓ) (ec83087_5746_1_423 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_14 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_106 (ec83087_5746_1_14 p) (ec83087_5746_1_322 p m ℓ) (ec83087_5746_1_423 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_5746_1_44 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_215 ec83087_5746_1_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_385 p m ℓ (ec83087_5746_1_382 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_215 ec83087_5746_1_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_431 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5746_1_33 p) ec83087_5746_1_27 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_79 p) ec83087_5746_1_199 → @Eq Real (ec83087_5746_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_5746_1_20 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_193 ec83087_5746_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_5746_1_20 p)) (ec83087_5746_1_79 p) ec83087_5746_1_193 ec83087_5746_1_199 (ec83087_5746_1_427 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5746_1_14 p)) (Nat.mul (nat_lit 80) ec83087_5746_1_186) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_359 p m ℓ (ec83087_5746_1_14 p) ec83087_5746_1_186 (nat_lit 80) (ec83087_5746_1_428 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_5746_1_14 p))) (Nat.mul (nat_lit 1000) ec83087_5746_1_187) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ (ec83087_5746_1_14 p) ec83087_5746_1_187 (nat_lit 1000) (ec83087_5746_1_430 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_104 (ec83087_5746_1_320 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_104 (ec83087_5746_1_76 p) (ec83087_5746_1_320 p m ℓ) (ec83087_5746_1_429 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_104 (ec83087_5746_1_76 p) (ec83087_5746_1_320 p m ℓ) (ec83087_5746_1_429 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_104 (ec83087_5746_1_76 p) (ec83087_5746_1_320 p m ℓ) (ec83087_5746_1_429 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 41808822271999)) ec83087_5746_1_280) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_280 Bool.false (nat_lit 41808822271999) (ec83087_5746_1_432 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_76 p) ec83087_5746_1_184 → @Eq Real (ec83087_5746_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_5746_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_190 ec83087_5746_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_5746_1_14 p)) (ec83087_5746_1_76 p) ec83087_5746_1_190 ec83087_5746_1_184 (ec83087_5746_1_435 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_20 p) ec83087_5746_1_189 → @Eq Real (ec83087_5746_1_20 p) (ec83087_5746_1_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_185 ec83087_5746_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (ec83087_5746_1_76 p) (ec83087_5746_1_20 p) ec83087_5746_1_185 ec83087_5746_1_189 (ec83087_5746_1_438 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_103 ec83087_5746_1_21 (ec83087_5746_1_318 p m ℓ) (ec83087_5746_1_436 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_103 ec83087_5746_1_21 (ec83087_5746_1_318 p m ℓ) (ec83087_5746_1_436 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_103 (ec83087_5746_1_318 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_103 ec83087_5746_1_21 (ec83087_5746_1_318 p m ℓ) (ec83087_5746_1_436 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5746_1_21)) (Nat.mul (nat_lit 10) ec83087_5746_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ ec83087_5746_1_21 ec83087_5746_1_180 (nat_lit 10) (ec83087_5746_1_443 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_21) (Nat.mul (nat_lit 256) ec83087_5746_1_179) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_359 p m ℓ ec83087_5746_1_21 ec83087_5746_1_179 (nat_lit 256) (ec83087_5746_1_442 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_82 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_101 (ec83087_5746_1_82 p) (ec83087_5746_1_313 p m ℓ) (ec83087_5746_1_444 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_101 (ec83087_5746_1_313 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_101 (ec83087_5746_1_82 p) (ec83087_5746_1_313 p m ℓ) (ec83087_5746_1_444 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_101 (ec83087_5746_1_82 p) (ec83087_5746_1_313 p m ℓ) (ec83087_5746_1_444 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_123 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_198 ec83087_5746_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_411 p m ℓ (ec83087_5746_1_377 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_198 ec83087_5746_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_450 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5746_1_120 p)).1

omit fit hP hm hL in
private theorem ec83087_5746_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_17 ec83087_5746_1_176 → @Eq Real ec83087_5746_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5746_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_182 ec83087_5746_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5746_1_21) ec83087_5746_1_17 ec83087_5746_1_182 ec83087_5746_1_176 (ec83087_5746_1_445 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_48 ec83087_5746_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_82 p) ec83087_5746_1_48) (Nat.add ec83087_5746_1_177 ec83087_5746_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_353 p m ℓ (ec83087_5746_1_82 p) ec83087_5746_1_48 ec83087_5746_1_177 ec83087_5746_1_143 (ec83087_5746_1_447 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_98 p) ec83087_5746_1_171 → @Eq Real (ec83087_5746_1_98 p) (ec83087_5746_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_178 ec83087_5746_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (ec83087_5746_1_82 p) (ec83087_5746_1_98 p) ec83087_5746_1_178 ec83087_5746_1_171 (ec83087_5746_1_449 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_99 (ec83087_5746_1_310 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_99 ec83087_5746_1_17 (ec83087_5746_1_310 p m ℓ) (ec83087_5746_1_448 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_99 ec83087_5746_1_17 (ec83087_5746_1_310 p m ℓ) (ec83087_5746_1_448 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_99 ec83087_5746_1_17 (ec83087_5746_1_310 p m ℓ) (ec83087_5746_1_448 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5746_1_276) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_276 Bool.false (nat_lit 12799) (ec83087_5746_1_451 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_96 ec83087_5746_1_15 (ec83087_5746_1_308 p m ℓ) (ec83087_5746_1_455 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_96 ec83087_5746_1_15 (ec83087_5746_1_308 p m ℓ) (ec83087_5746_1_455 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_96 (ec83087_5746_1_308 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_96 ec83087_5746_1_15 (ec83087_5746_1_308 p m ℓ) (ec83087_5746_1_455 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_283 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_278 ec83087_5746_1_283) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_278 ec83087_5746_1_283 Bool.false Bool.false (ec83087_5746_1_458 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_5746_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_210 ec83087_5746_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_400 p m ℓ (ec83087_5746_1_398 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_210 ec83087_5746_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_463 p m ℓ (ec83087_5746_1_46 p ec83087_5746_1_29 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_111 ec83087_5746_1_162 → @Eq Real ec83087_5746_1_111 ec83087_5746_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_174 ec83087_5746_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ ec83087_5746_1_15 ec83087_5746_1_111 ec83087_5746_1_174 ec83087_5746_1_162 (ec83087_5746_1_460 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_98 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_88 (ec83087_5746_1_98 p) (ec83087_5746_1_300 p m ℓ) (ec83087_5746_1_461 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_88 (ec83087_5746_1_300 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_88 (ec83087_5746_1_98 p) (ec83087_5746_1_300 p m ℓ) (ec83087_5746_1_461 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_98 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_88 (ec83087_5746_1_98 p) (ec83087_5746_1_300 p m ℓ) (ec83087_5746_1_461 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 27399829764177919999999)) ec83087_5746_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_277 Bool.false (nat_lit 27399829764177919999999) (ec83087_5746_1_464 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_14 p) ec83087_5746_1_186 → @LE.le Real Real.instLE (ec83087_5746_1_98 p) (ec83087_5746_1_14 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_172 ec83087_5746_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_357 p m ℓ (ec83087_5746_1_98 p) (ec83087_5746_1_14 p) ec83087_5746_1_172 ec83087_5746_1_186 (ec83087_5746_1_468 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_77 (ec83087_5746_1_85 p) (ec83087_5746_1_296 p m ℓ) (ec83087_5746_1_467 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_77 (ec83087_5746_1_85 p) (ec83087_5746_1_296 p m ℓ) (ec83087_5746_1_467 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_77 (ec83087_5746_1_296 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_77 (ec83087_5746_1_85 p) (ec83087_5746_1_296 p m ℓ) (ec83087_5746_1_467 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_279 ec83087_5746_1_282) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_279 ec83087_5746_1_282 Bool.false Bool.false (ec83087_5746_1_469 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_119 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_94 p) ec83087_5746_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_195 ec83087_5746_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_416 p m ℓ (ec83087_5746_1_386 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_48 ec83087_5746_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_85 p) ec83087_5746_1_48) (Nat.add ec83087_5746_1_169 ec83087_5746_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_353 p m ℓ (ec83087_5746_1_85 p) ec83087_5746_1_48 ec83087_5746_1_169 ec83087_5746_1_143 (ec83087_5746_1_471 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_97 p) ec83087_5746_1_168 → @Eq Real (ec83087_5746_1_97 p) (ec83087_5746_1_85 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_170 ec83087_5746_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (ec83087_5746_1_85 p) (ec83087_5746_1_97 p) ec83087_5746_1_170 ec83087_5746_1_168 (ec83087_5746_1_472 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_70 (ec83087_5746_1_285 p m ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_70 (ec83087_5746_1_97 p) (ec83087_5746_1_285 p m ℓ) (ec83087_5746_1_473 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_97 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_70 (ec83087_5746_1_97 p) (ec83087_5746_1_285 p m ℓ) (ec83087_5746_1_473 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_97 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_70 (ec83087_5746_1_97 p) (ec83087_5746_1_285 p m ℓ) (ec83087_5746_1_473 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_195 ec83087_5746_1_284) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_475 p m ℓ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_5746_1_117 p) (ec83087_5746_1_81 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5746_1_67 (ec83087_5746_1_81 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))) ((by decide +kernel))).1 ((ec83087_5746_1_63 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5746_1_108 (ec83087_5746_1_24 p) ec83087_5746_1_345 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1)))

omit fit hP hm hL in
private theorem ec83087_5746_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_44 p) ec83087_5746_1_214 → @LE.le Real Real.instLE (ec83087_5746_1_97 p) (ec83087_5746_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_167 ec83087_5746_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_357 p m ℓ (ec83087_5746_1_97 p) (ec83087_5746_1_44 p) ec83087_5746_1_167 ec83087_5746_1_214 (ec83087_5746_1_480 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_84 p ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_66 (ec83087_5746_1_84 p ℓ) (ec83087_5746_1_271 p m) (ec83087_5746_1_478 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_66 (ec83087_5746_1_271 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_66 (ec83087_5746_1_84 p ℓ) (ec83087_5746_1_271 p m) (ec83087_5746_1_478 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_84 p ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_66 (ec83087_5746_1_84 p ℓ) (ec83087_5746_1_271 p m) (ec83087_5746_1_478 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5746_1_303) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_303 Bool.false (nat_lit 12799) (ec83087_5746_1_481 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_39 m) ec83087_5746_1_163 → @LT.lt Real Real.instLT (ec83087_5746_1_84 p ℓ) (ec83087_5746_1_39 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_165 ec83087_5746_1_163) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_360 p m ℓ (ec83087_5746_1_84 p ℓ) (ec83087_5746_1_39 m) ec83087_5746_1_165 ec83087_5746_1_163 (ec83087_5746_1_483 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_39 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_62 (ec83087_5746_1_39 m) (ec83087_5746_1_252 p) (ec83087_5746_1_484 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_39 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_62 (ec83087_5746_1_39 m) (ec83087_5746_1_252 p) (ec83087_5746_1_484 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_62 (ec83087_5746_1_252 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_62 (ec83087_5746_1_39 m) (ec83087_5746_1_252 p) (ec83087_5746_1_484 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_60 ec83087_5746_1_111 (ec83087_5746_1_226 p) (ec83087_5746_1_490 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_60 (ec83087_5746_1_226 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_60 ec83087_5746_1_111 (ec83087_5746_1_226 p) (ec83087_5746_1_490 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_60 ec83087_5746_1_111 (ec83087_5746_1_226 p) (ec83087_5746_1_490 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_203 p) ec83087_5746_1_192 → @LE.le Real Real.instLE (ec83087_5746_1_39 m) (ec83087_5746_1_203 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_164 ec83087_5746_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_357 p m ℓ (ec83087_5746_1_39 m) (ec83087_5746_1_203 p) ec83087_5746_1_164 ec83087_5746_1_192 (ec83087_5746_1_488 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_54 (ec83087_5746_1_78 p) (ec83087_5746_1_181 p) (ec83087_5746_1_492 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_54 (ec83087_5746_1_78 p) (ec83087_5746_1_181 p) (ec83087_5746_1_492 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_54 (ec83087_5746_1_181 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_54 (ec83087_5746_1_78 p) (ec83087_5746_1_181 p) (ec83087_5746_1_492 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_45 p) ec83087_5746_1_205 → @LE.le Real Real.instLE ec83087_5746_1_111 (ec83087_5746_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_161 ec83087_5746_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_357 p m ℓ ec83087_5746_1_111 (ec83087_5746_1_45 p) ec83087_5746_1_161 ec83087_5746_1_205 (ec83087_5746_1_493 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_93 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_49 (ec83087_5746_1_93 p) ec83087_5746_1_134 (ec83087_5746_1_497 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_49 ec83087_5746_1_134 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_49 (ec83087_5746_1_93 p) ec83087_5746_1_134 (ec83087_5746_1_497 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (ec83087_5746_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_49 (ec83087_5746_1_93 p) ec83087_5746_1_134 (ec83087_5746_1_497 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_78 p))) ec83087_5746_1_159 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_78 p) ec83087_5746_1_159 (ec83087_5746_1_496 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5746_1_14 p)) ec83087_5746_1_191 → @Eq Real (ec83087_5746_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5746_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_160 ec83087_5746_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_356 p m ℓ (ec83087_5746_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5746_1_14 p)) ec83087_5746_1_160 ec83087_5746_1_191 (ec83087_5746_1_495 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_119 p) (ec83087_5746_1_127 p)) (Nat.add ec83087_5746_1_196 ec83087_5746_1_197) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_415 p m ℓ (ec83087_5746_1_410 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_41) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_41 ec83087_5746_1_80 ec83087_5746_1_102 (ec83087_5746_1_500 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_41 ec83087_5746_1_102 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_41 ec83087_5746_1_80 ec83087_5746_1_102 (ec83087_5746_1_500 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_41) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_41 ec83087_5746_1_80 ec83087_5746_1_102 (ec83087_5746_1_500 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_93 p) ec83087_5746_1_155 → @Eq Real (ec83087_5746_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_78 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_159 ec83087_5746_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_78 p)) (ec83087_5746_1_93 p) ec83087_5746_1_159 ec83087_5746_1_155 (ec83087_5746_1_502 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (ec83087_5746_1_109 p) ec83087_5746_1_222 → @Eq Real (ec83087_5746_1_109 p) (ec83087_5746_1_93 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_156 ec83087_5746_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (ec83087_5746_1_93 p) (ec83087_5746_1_109 p) ec83087_5746_1_156 ec83087_5746_1_222 (ec83087_5746_1_499 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_26) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_26 ec83087_5746_1_19 ec83087_5746_1_74 (ec83087_5746_1_506 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_26 ec83087_5746_1_74 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_26 ec83087_5746_1_19 ec83087_5746_1_74 (ec83087_5746_1_506 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_26) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_26 ec83087_5746_1_19 ec83087_5746_1_74 (ec83087_5746_1_506 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5746_1_80) (Nat.mul (nat_lit 406) ec83087_5746_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_363 p m ℓ (nat_lit 406) (ec83087_5746_1_505 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5746_1_80) (Nat.mul (nat_lit 100) ec83087_5746_1_151) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_363 p m ℓ (nat_lit 100) (ec83087_5746_1_505 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5746_1_80)) (Nat.mul (nat_lit 594) ec83087_5746_1_153) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ ec83087_5746_1_80 ec83087_5746_1_153 (nat_lit 594) (ec83087_5746_1_507 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_22 ec83087_5746_1_141 → @Eq Real ec83087_5746_1_22 ec83087_5746_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_153 ec83087_5746_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ ec83087_5746_1_80 ec83087_5746_1_22 ec83087_5746_1_153 ec83087_5746_1_141 (ec83087_5746_1_507 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_79 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_5746_1_20 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_193 ec83087_5746_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_433 p m ℓ (ec83087_5746_1_403 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_193 ec83087_5746_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_517 p m ℓ (ec83087_5746_1_58 p).2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 ec83087_5746_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ ec83087_5746_1_4 ec83087_5746_1_22 ec83087_5746_1_55 (ec83087_5746_1_511 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) ec83087_5746_1_4 ec83087_5746_1_55 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_350 p m ℓ ec83087_5746_1_4 ec83087_5746_1_22 ec83087_5746_1_55 (ec83087_5746_1_511 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 ec83087_5746_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ ec83087_5746_1_4 ec83087_5746_1_22 ec83087_5746_1_55 (ec83087_5746_1_511 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_19)) (Nat.mul (nat_lit 256) ec83087_5746_1_148) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ ec83087_5746_1_19 ec83087_5746_1_148 (nat_lit 256) (ec83087_5746_1_510 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_21) ec83087_5746_1_183 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5746_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_154 ec83087_5746_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_357 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5746_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_21) ec83087_5746_1_154 ec83087_5746_1_183 (ec83087_5746_1_515 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5746_1_272) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_272 Bool.false (nat_lit 12799) (ec83087_5746_1_518 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5746_1_136 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_351 p m ℓ (nat_lit 1) ec83087_5746_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2634217926055930883270312916)) (ec83087_5746_1_520 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ)) ec83087_5746_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5746_1_136 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_349 p m ℓ (nat_lit 1) ec83087_5746_1_36 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2634217926055930883270312916)) (ec83087_5746_1_520 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5746_1_22)) (Nat.mul (nat_lit 10) ec83087_5746_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ ec83087_5746_1_22 ec83087_5746_1_144 (nat_lit 10) (ec83087_5746_1_519 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_5746_1_22) (Nat.mul (nat_lit 2) ec83087_5746_1_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_359 p m ℓ ec83087_5746_1_22 ec83087_5746_1_141 (nat_lit 2) (ec83087_5746_1_521 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_109 p) (ec83087_5746_1_93 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_156 ec83087_5746_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_509 p m ℓ (ec83087_5746_1_349 p m ℓ ec83087_5746_1_135 (ec83087_5746_1_109 p) (ec83087_5746_1_346 p m ℓ) (ec83087_5746_1_352 p m ℓ))

omit fit hP hm hL in
private theorem ec83087_5746_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5746_1_80) ec83087_5746_1_157 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5746_1_80) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_152 ec83087_5746_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_357 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5746_1_80) ec83087_5746_1_152 ec83087_5746_1_157 (ec83087_5746_1_522 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_156 ec83087_5746_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_529 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_5746_1_107 p) (ec83087_5746_1_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5746_1_107 p) (ec83087_5746_1_83 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5746_1_36 (ec83087_5746_1_83 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))

omit fit hP hm hL in
private theorem ec83087_5746_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5746_1_36) (Nat.mul (nat_lit 1048576) ec83087_5746_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_359 p m ℓ ec83087_5746_1_36 ec83087_5746_1_139 (nat_lit 1048576) (ec83087_5746_1_526 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5746_1_36)) (Nat.mul (nat_lit 69) ec83087_5746_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_358 p m ℓ ec83087_5746_1_36 ec83087_5746_1_140 (nat_lit 69) (ec83087_5746_1_525 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_19 ec83087_5746_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_40 ec83087_5746_1_19) (Nat.add ec83087_5746_1_149 ec83087_5746_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_353 p m ℓ ec83087_5746_1_40 ec83087_5746_1_19 ec83087_5746_1_149 ec83087_5746_1_147 (ec83087_5746_1_528 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5746_1_17) ec83087_5746_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_37 ec83087_5746_1_17)) (Nat.add ec83087_5746_1_146 ec83087_5746_1_175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_37 ec83087_5746_1_17 ec83087_5746_1_146 ec83087_5746_1_175 (ec83087_5746_1_527 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_5746_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_264 Bool.false (nat_lit 25599) (ec83087_5746_1_531 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (ec83087_5746_1_97 p) (ec83087_5746_1_44 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_167 ec83087_5746_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_482 p m ℓ (ec83087_5746_1_379 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_167 ec83087_5746_1_214) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_537 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5746_1_90 p) (ec83087_5746_1_33 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_5746_1_86 p).1)

omit fit hP hm hL in
private theorem ec83087_5746_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5746_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add (nat_lit 0) ec83087_5746_1_139) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_360 p m ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5746_1_36 (nat_lit 0) ec83087_5746_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5746_1_348 p m ℓ)) (ec83087_5746_1_526 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add (nat_lit 0) ec83087_5746_1_139) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_539 p m ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_5746_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5746_1_80) ec83087_5746_1_158 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5746_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5746_1_80) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_145 ec83087_5746_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_360 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5746_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5746_1_80) ec83087_5746_1_145 ec83087_5746_1_158 (ec83087_5746_1_533 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_230 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_267 ec83087_5746_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_267 ec83087_5746_1_230 Bool.false Bool.false (ec83087_5746_1_536 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 418088222719999999)) ec83087_5746_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_266 Bool.false (nat_lit 418088222719999999) (ec83087_5746_1_538 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 187881917059319252123029828)) ec83087_5746_1_142) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_142 Bool.true (nat_lit 187881917059319252123029828) (ec83087_5746_1_540 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_20 p) (ec83087_5746_1_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_185 ec83087_5746_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_441 p m ℓ (ec83087_5746_1_424 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_185 ec83087_5746_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_545 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5746_1_68 p) (ec83087_5746_1_23 p))

omit fit hP hm hL in
private theorem ec83087_5746_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 639999)) ec83087_5746_1_263) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_263 Bool.false (nat_lit 639999) (ec83087_5746_1_546 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_5746_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_190 ec83087_5746_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_440 p m ℓ (ec83087_5746_1_437 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_190 ec83087_5746_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_548 p m ℓ (ec83087_5746_1_59 p).2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE ec83087_5746_1_111 (ec83087_5746_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_161 ec83087_5746_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_498 p m ℓ (ec83087_5746_1_390 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 639999)) ec83087_5746_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_265 Bool.false (nat_lit 639999) (ec83087_5746_1_549 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_161 ec83087_5746_1_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_550 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_5746_1_108 (ec83087_5746_1_24 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_5746_1_345)

omit fit hP hm hL in
private theorem ec83087_5746_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (ec83087_5746_1_79 p) (ec83087_5746_1_84 p ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_200 ec83087_5746_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_407 p m ℓ (ec83087_5746_1_485 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_200 ec83087_5746_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_553 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5746_1_72 p) (ec83087_5746_1_75 p ℓ) (ec83087_5746_1_11 p ℓ) (ec83087_5746_1_225 p))

omit fit hP hm hL in
private theorem ec83087_5746_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_274 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_268 ec83087_5746_1_274) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_268 ec83087_5746_1_274 Bool.false Bool.false (ec83087_5746_1_551 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 8219948929253375999974399)) ec83087_5746_1_258) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_258 Bool.false (nat_lit 8219948929253375999974399) (ec83087_5746_1_552 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_278 ec83087_5746_1_283) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_462 p m ℓ (ec83087_5746_1_426 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5746_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_259 Bool.false (nat_lit 12799) (ec83087_5746_1_554 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_262 ec83087_5746_1_270) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_262 ec83087_5746_1_270 Bool.false Bool.false (ec83087_5746_1_556 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_240 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_261 ec83087_5746_1_240) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_261 ec83087_5746_1_240 Bool.false Bool.true (ec83087_5746_1_558 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (ec83087_5746_1_98 p) (ec83087_5746_1_14 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_172 ec83087_5746_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_470 p m ℓ (ec83087_5746_1_428 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_172 ec83087_5746_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_561 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5746_1_87 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5746_1_12 p) (ec83087_5746_1_91 p))

omit fit hP hm hL in
private theorem ec83087_5746_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 637951999)) ec83087_5746_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_255 Bool.false (nat_lit 637951999) (ec83087_5746_1_562 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec83087_5746_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_5746_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_182 ec83087_5746_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_452 p m ℓ (ec83087_5746_1_456 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_182 ec83087_5746_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_564 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5746_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (ec83087_5746_1_39 m) (ec83087_5746_1_203 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_164 ec83087_5746_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_494 p m ℓ (ec83087_5746_1_417 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_279 ec83087_5746_1_282) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_474 p m ℓ (ec83087_5746_1_439 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 8219948929253375999974399)) ec83087_5746_1_256) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_256 Bool.false (nat_lit 8219948929253375999974399) (ec83087_5746_1_565 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_293 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_257 ec83087_5746_1_293) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_257 ec83087_5746_1_293 Bool.false Bool.true (ec83087_5746_1_563 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_247 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_260 ec83087_5746_1_247) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_260 ec83087_5746_1_247 Bool.false Bool.false (ec83087_5746_1_568 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_315 ec83087_5746_1_317) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_315 ec83087_5746_1_317 Bool.false Bool.false (ec83087_5746_1_567 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_98 p) (ec83087_5746_1_82 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_178 ec83087_5746_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_454 p m ℓ (ec83087_5746_1_466 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_178 ec83087_5746_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_572 p m ℓ (ec83087_5746_1_89 p).2

omit fit hP hm hL in
private theorem ec83087_5746_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 637951999)) ec83087_5746_1_250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_250 Bool.false (nat_lit 637951999) (ec83087_5746_1_573 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_119 p) (ec83087_5746_1_127 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_194 ec83087_5746_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_422 p m ℓ (ec83087_5746_1_504 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_5746_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_160 ec83087_5746_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_503 p m ℓ (ec83087_5746_1_434 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_160 ec83087_5746_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_576 p m ℓ (ec83087_5746_1_18 p ec83087_5746_1_30 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5746_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_5746_1_248) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_248 Bool.false (nat_lit 25599) (ec83087_5746_1_577 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_97 p) (ec83087_5746_1_85 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_170 ec83087_5746_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_477 p m ℓ (ec83087_5746_1_479 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_170 ec83087_5746_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_579 p m ℓ (ec83087_5746_1_86 p).2

omit fit hP hm hL in
private theorem ec83087_5746_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec83087_5746_1_111 ec83087_5746_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_174 ec83087_5746_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_465 p m ℓ (ec83087_5746_1_491 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_174 ec83087_5746_1_162) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_581 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5746_1_108 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5746_1_100)

omit fit hP hm hL in
private theorem ec83087_5746_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 418088222719999999)) ec83087_5746_1_243) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_243 Bool.false (nat_lit 418088222719999999) (ec83087_5746_1_580 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 8219948929253375999974399)) ec83087_5746_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_241 Bool.false (nat_lit 8219948929253375999974399) (ec83087_5746_1_582 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_246 ec83087_5746_1_253) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_246 ec83087_5746_1_253 Bool.false Bool.false (ec83087_5746_1_583 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_5746_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_154 ec83087_5746_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_523 p m ℓ (ec83087_5746_1_446 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_154 ec83087_5746_1_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_586 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit fit hP hm hL in
private theorem ec83087_5746_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_244 ec83087_5746_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_244 ec83087_5746_1_289 Bool.false Bool.false (ec83087_5746_1_584 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 321091755048959999998999)) ec83087_5746_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_245 Bool.false (nat_lit 321091755048959999998999) (ec83087_5746_1_587 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (ec83087_5746_1_84 p ℓ) (ec83087_5746_1_39 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_165 ec83087_5746_1_163) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_487 p m ℓ (ec83087_5746_1_489 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_82 p) ec83087_5746_1_48) (Nat.add ec83087_5746_1_177 ec83087_5746_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_453 p m ℓ (ec83087_5746_1_532 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_37 ec83087_5746_1_17)) (Nat.add ec83087_5746_1_146 ec83087_5746_1_175) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_535 p m ℓ (ec83087_5746_1_457 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_15 ec83087_5746_1_173 → @Eq Real ec83087_5746_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_37 ec83087_5746_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_238 ec83087_5746_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_355 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_37 ec83087_5746_1_17) ec83087_5746_1_15 ec83087_5746_1_238 ec83087_5746_1_173 (ec83087_5746_1_592 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_85 p) ec83087_5746_1_48) (Nat.add ec83087_5746_1_169 ec83087_5746_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_476 p m ℓ (ec83087_5746_1_532 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5746_1_93 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5746_1_78 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_159 ec83087_5746_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_508 p m ℓ (ec83087_5746_1_501 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_159 ec83087_5746_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_595 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5746_1_73 p)).1

omit fit hP hm hL in
private theorem ec83087_5746_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 25599)) ec83087_5746_1_234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_234 Bool.false (nat_lit 25599) (ec83087_5746_1_596 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_249 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_235 ec83087_5746_1_249) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_235 ec83087_5746_1_249 Bool.false Bool.false (ec83087_5746_1_597 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec83087_5746_1_22 ec83087_5746_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_153 ec83087_5746_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_516 p m ℓ (ec83087_5746_1_521 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_153 ec83087_5746_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_599 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5746_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 82199489292533759999718399)) ec83087_5746_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_228 Bool.false (nat_lit 82199489292533759999718399) (ec83087_5746_1_600 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_5746_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_5746_1_80) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_152 ec83087_5746_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_530 p m ℓ (ec83087_5746_1_513 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_152 ec83087_5746_1_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_602 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5746_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5746_1_348 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_40 ec83087_5746_1_19) (Nat.add ec83087_5746_1_149 ec83087_5746_1_147) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_534 p m ℓ (ec83087_5746_1_512 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_5746_1_232) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_232 Bool.false (nat_lit 49) (ec83087_5746_1_603 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_5746_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_5746_1_80) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_145 ec83087_5746_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_541 p m ℓ (ec83087_5746_1_514 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_145 ec83087_5746_1_158) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_606 p m ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

omit fit hP hm hL in
private theorem ec83087_5746_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_150 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_233 ec83087_5746_1_150) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_233 ec83087_5746_1_150 Bool.false Bool.true (ec83087_5746_1_605 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_82 p) ec83087_5746_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_213 ec83087_5746_1_239) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_393 p m ℓ (ec83087_5746_1_591 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_213 ec83087_5746_1_239) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_609 p m ℓ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5746_1_82 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5746_1_33 p) ec83087_5746_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

omit fit hP hm hL in
private theorem ec83087_5746_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 2729279917916159999991040)) ec83087_5746_1_229) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_229 Bool.true (nat_lit 2729279917916159999991040) (ec83087_5746_1_607 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 637951999)) ec83087_5746_1_294) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_294 Bool.true (nat_lit 637951999) (ec83087_5746_1_610 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_231 ec83087_5746_1_269) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_231 ec83087_5746_1_269 Bool.true Bool.false (ec83087_5746_1_611 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_295 ec83087_5746_1_254) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_295 ec83087_5746_1_254 Bool.true Bool.false (ec83087_5746_1_612 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec83087_5746_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_40 ec83087_5746_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_221 ec83087_5746_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_369 p m ℓ (ec83087_5746_1_604 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_221 ec83087_5746_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_615 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5746_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec83087_5746_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_290 Bool.false (nat_lit 12799) (ec83087_5746_1_616 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5746_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5746_1_85 p) ec83087_5746_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_206 ec83087_5746_1_236) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_406 p m ℓ (ec83087_5746_1_594 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_206 ec83087_5746_1_236) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_618 p m ℓ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5746_1_85 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5746_1_24 p) ec83087_5746_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

omit fit hP hm hL in
private theorem ec83087_5746_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_268 ec83087_5746_1_274) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_555 p m ℓ (ec83087_5746_1_524 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 418088222719999999)) ec83087_5746_1_292) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_292 Bool.true (nat_lit 418088222719999999) (ec83087_5746_1_619 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_262 ec83087_5746_1_270) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_559 p m ℓ (ec83087_5746_1_543 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec83087_5746_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5746_1_37 ec83087_5746_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_238 ec83087_5746_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_593 p m ℓ (ec83087_5746_1_459 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_238 ec83087_5746_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_623 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

omit fit hP hm hL in
private theorem ec83087_5746_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ (nat_lit 8219948929253375999974399)) ec83087_5746_1_288) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ ec83087_5746_1_288 Bool.false (nat_lit 8219948929253375999974399) (ec83087_5746_1_624 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_287 ec83087_5746_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_401 p m ℓ (ec83087_5746_1_617 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_319 ec83087_5746_1_301) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_319 ec83087_5746_1_301 Bool.false Bool.false (ec83087_5746_1_626 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_315 ec83087_5746_1_317) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_571 p m ℓ (ec83087_5746_1_557 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_330 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_333 ec83087_5746_1_330) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_333 ec83087_5746_1_330 Bool.false Bool.false (ec83087_5746_1_628 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_267 ec83087_5746_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_542 p m ℓ (ec83087_5746_1_601 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_260 ec83087_5746_1_247) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_570 p m ℓ (ec83087_5746_1_589 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_246 ec83087_5746_1_253) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_585 p m ℓ (ec83087_5746_1_574 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_307 ec83087_5746_1_309) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_307 ec83087_5746_1_309 Bool.false Bool.false (ec83087_5746_1_631 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_305 ec83087_5746_1_311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_305 ec83087_5746_1_311 Bool.false Bool.false (ec83087_5746_1_632 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_233 ec83087_5746_1_150) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_608 p m ℓ (ec83087_5746_1_544 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_302 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_275 ec83087_5746_1_302) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_275 ec83087_5746_1_302 Bool.true Bool.true (ec83087_5746_1_635 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_231 ec83087_5746_1_269) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_613 p m ℓ (ec83087_5746_1_547 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_235 ec83087_5746_1_249) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_598 p m ℓ (ec83087_5746_1_578 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_299 ec83087_5746_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_299 ec83087_5746_1_312 Bool.false Bool.false (ec83087_5746_1_638 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_257 ec83087_5746_1_293) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_569 p m ℓ (ec83087_5746_1_621 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_316 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_314 ec83087_5746_1_316) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_314 ec83087_5746_1_316 Bool.true Bool.true (ec83087_5746_1_640 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_244 ec83087_5746_1_289) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_588 p m ℓ (ec83087_5746_1_625 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_305 ec83087_5746_1_311) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_634 p m ℓ (ec83087_5746_1_620 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_307 ec83087_5746_1_309) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_633 p m ℓ (ec83087_5746_1_622 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_319 ec83087_5746_1_301) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_627 p m ℓ (ec83087_5746_1_630 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_275 ec83087_5746_1_302) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_636 p m ℓ (ec83087_5746_1_637 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_328 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_321 ec83087_5746_1_328) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_321 ec83087_5746_1_328 Bool.true Bool.false (ec83087_5746_1_646 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_299 ec83087_5746_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_639 p m ℓ (ec83087_5746_1_642 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_326 ec83087_5746_1_327) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_326 ec83087_5746_1_327 Bool.false Bool.false (ec83087_5746_1_648 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_333 ec83087_5746_1_330) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_629 p m ℓ (ec83087_5746_1_645 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_321 ec83087_5746_1_328) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_647 p m ℓ (ec83087_5746_1_643 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_340 ec83087_5746_1_362) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_340 ec83087_5746_1_362 Bool.true Bool.false (ec83087_5746_1_651 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_326 ec83087_5746_1_327) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_649 p m ℓ (ec83087_5746_1_644 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_364 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_343 ec83087_5746_1_364) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_343 ec83087_5746_1_364 Bool.false Bool.true (ec83087_5746_1_653 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_340 ec83087_5746_1_362) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_652 p m ℓ (ec83087_5746_1_650 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) ec83087_5746_1_366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add ec83087_5746_1_365 ec83087_5746_1_366) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ ec83087_5746_1_365 ec83087_5746_1_366 Bool.true Bool.true (ec83087_5746_1_655 p m ℓ)

omit fit hP hm hL in
private theorem ec83087_5746_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_361 p m ℓ

omit fit hP hm hL in
private theorem ec83087_5746_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5746_1_348 p m ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5746_1_354 p m ℓ

omit fit hP hm hL in
private theorem ec83087_5746_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), Not (@LE.le Nat instLENat m (ec83087_5746_1_64 p ℓ)) → @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (ec83087_5746_1_658 p ℓ)) (@Nat.cast Real Real.instNatCast m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (h : Not (@LE.le Nat instLENat m (ec83087_5746_1_64 p ℓ))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842 m (ec83087_5746_1_658 p ℓ) h).1

omit fit hP hm hL in
private theorem ec83087_5746_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), Not (@LE.le Nat instLENat m (ec83087_5746_1_64 p ℓ)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5746_1_13 m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (h : Not (@LE.le Nat instLENat m (ec83087_5746_1_64 p ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5746_1_657 p ℓ) (ec83087_5746_1_13 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec83087_5746_1_658 p ℓ)).1 (ec83087_5746_1_661 p m ℓ h)

omit fit hP hm hL in
private theorem ec83087_5746_1_663_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ∀ (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), Not (@LE.le Nat instLENat m (ec83087_5746_1_64 p ℓ)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (h : Not (@LE.le Nat instLENat m (ec83087_5746_1_64 p ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 2634217926055930883270312916) ec83087_5746_1_136 (ec83087_5746_1_347 p m ℓ) (Nat.add ec83087_5746_1_365 ec83087_5746_1_366) (ec83087_5746_1_656 p m ℓ (ec83087_5746_1_654 p m ℓ (ec83087_5746_1_660 p m ℓ ec83087_5746_1_332 ec83087_5746_1_335 Bool.true Bool.true (ec83087_5746_1_641 p m ℓ (ec83087_5746_1_614 p m ℓ (ec83087_5746_1_659 p m ℓ ec83087_5746_1_251 Bool.false (nat_lit 12799) (ec83087_5746_1_566 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5746_1_13 m) (ec83087_5746_1_201 p) hm (ec83087_5746_1_662 p m ℓ h)))))) (ec83087_5746_1_660 p m ℓ ec83087_5746_1_324 ec83087_5746_1_306 Bool.false Bool.true (ec83087_5746_1_660 p m ℓ ec83087_5746_1_298 ec83087_5746_1_304 Bool.false Bool.false (ec83087_5746_1_659 p m ℓ ec83087_5746_1_297 Bool.false (nat_lit 12799) (ec83087_5746_1_575 p m ℓ ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5746_1_117 p) (ec83087_5746_1_125 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5746_1_13 m) (ec83087_5746_1_201 p) (ec83087_5746_1_662 p m ℓ h) hm)))) (ec83087_5746_1_486 p m ℓ)) (ec83087_5746_1_560 p m ℓ (ec83087_5746_1_659 p m ℓ ec83087_5746_1_237 Bool.true (nat_lit 12799) (ec83087_5746_1_590 p m ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_5746_1_657 p ℓ) (ec83087_5746_1_13 m) (ec83087_5746_1_661 p m ℓ h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5746_1_72 p) (ec83087_5746_1_657 p ℓ) (ec83087_5746_1_225 p) (ec83087_5746_1_11 p ℓ)))))))))) ((by decide +kernel))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5746_1_663_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5746_1_663_q842_oai
