-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_1767_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:45.794383+00:00
-- url     : https://prove2.me/submissions/f9b75da7-e1df-4775-bb6e-24f3e3feed9e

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
import Definitions.hex_d6.hex_3d.Def_OAIQ842AE005
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

private theorem ec70722_1642_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_92 (ec70722_1642_1_263 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_92 (ec70722_1642_1_6 σ) (ec70722_1642_1_263 p σ m) (ec70722_1642_1_268 p σ m)

private theorem ec70722_1642_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_91 (ec70722_1642_1_262 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_91 (ec70722_1642_1_31 p) (ec70722_1642_1_262 p σ m) (ec70722_1642_1_286 p σ m)

private theorem ec70722_1642_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_90 (ec70722_1642_1_261 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_90 (ec70722_1642_1_15 p) (ec70722_1642_1_261 p σ m) (ec70722_1642_1_287 p σ m)

private theorem ec70722_1642_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_89 (ec70722_1642_1_260 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_89 (ec70722_1642_1_64 p) (ec70722_1642_1_260 p σ m) (ec70722_1642_1_289 p σ m)

private theorem ec70722_1642_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_88 (ec70722_1642_1_256 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_88 ec70722_1642_1_9 (ec70722_1642_1_256 p σ m) (ec70722_1642_1_291 p σ m)

private theorem ec70722_1642_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_86 (ec70722_1642_1_255 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_86 (ec70722_1642_1_73 p) (ec70722_1642_1_255 p σ m) (ec70722_1642_1_295 p σ m)

private theorem ec70722_1642_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_82 (ec70722_1642_1_254 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_82 (ec70722_1642_1_57 σ) (ec70722_1642_1_254 p σ m) (ec70722_1642_1_300 p σ m)

private theorem ec70722_1642_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_81 (ec70722_1642_1_253 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_81 (ec70722_1642_1_62 p) (ec70722_1642_1_253 p σ m) (ec70722_1642_1_306 p σ m)

private theorem ec70722_1642_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_80 (ec70722_1642_1_251 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_80 (ec70722_1642_1_74 p) (ec70722_1642_1_251 p σ m) (ec70722_1642_1_311 p σ m)

private theorem ec70722_1642_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_77 (ec70722_1642_1_248 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_77 (ec70722_1642_1_56 p) (ec70722_1642_1_248 p σ m) (ec70722_1642_1_316 p σ m)

private theorem ec70722_1642_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_76 (ec70722_1642_1_246 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_76 (ec70722_1642_1_68 p) (ec70722_1642_1_246 p σ m) (ec70722_1642_1_323 p σ m)

private theorem ec70722_1642_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_75 (ec70722_1642_1_243 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_75 (ec70722_1642_1_71 σ) (ec70722_1642_1_243 p σ m) (ec70722_1642_1_334 p σ m)

private theorem ec70722_1642_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_72 (ec70722_1642_1_238 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_72 (ec70722_1642_1_96 p) (ec70722_1642_1_238 p σ m) (ec70722_1642_1_341 p σ m)

private theorem ec70722_1642_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_66 (ec70722_1642_1_231 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_66 (ec70722_1642_1_145 p σ) (ec70722_1642_1_231 p m) (ec70722_1642_1_347 p σ m)

private theorem ec70722_1642_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_54 (ec70722_1642_1_227 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) (Nat.mul (nat_lit 256) ec70722_1642_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_279 p σ m ec70722_1642_1_11 ec70722_1642_1_133 (nat_lit 256) (ec70722_1642_1_359 p σ m)

private theorem ec70722_1642_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11)) (Nat.mul (nat_lit 10) ec70722_1642_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_11 ec70722_1642_1_132 (nat_lit 10) (ec70722_1642_1_358 p σ m)

private theorem ec70722_1642_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_49 (ec70722_1642_1_223 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_14 ec70722_1642_1_130 → @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) ec70722_1642_1_14 ec70722_1642_1_134 ec70722_1642_1_130 (ec70722_1642_1_363 p σ m)

private theorem ec70722_1642_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_47 (ec70722_1642_1_210 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_45 (ec70722_1642_1_199 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_45 (ec70722_1642_1_24 m) (ec70722_1642_1_199 p) (ec70722_1642_1_368 p σ m)

private theorem ec70722_1642_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_40 ec70722_1642_1_174 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_40 (ec70722_1642_1_85 p) ec70722_1642_1_174 (ec70722_1642_1_374 p σ m)

private theorem ec70722_1642_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_36 ec70722_1642_1_123 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_36 ec70722_1642_1_87 ec70722_1642_1_123 (ec70722_1642_1_375 p σ m)

private theorem ec70722_1642_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_30 ec70722_1642_1_79 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_19 ec70722_1642_1_58 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63)) (Nat.mul (nat_lit 594) ec70722_1642_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_63 ec70722_1642_1_112 (nat_lit 594) (ec70722_1642_1_384 p σ m)

private theorem ec70722_1642_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_5 ec70722_1642_1_35 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_5 ec70722_1642_1_25 ec70722_1642_1_35 (ec70722_1642_1_388 p σ m)

private theorem ec70722_1642_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_135 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_275 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_117 ec70722_1642_1_135 (ec70722_1642_1_390 p σ m)

private theorem ec70722_1642_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m (nat_lit 1) ec70722_1642_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 543506214516)) (ec70722_1642_1_395 p σ m)

private theorem ec70722_1642_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_13)) (Nat.mul (nat_lit 10) ec70722_1642_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_13 ec70722_1642_1_99 (nat_lit 10) (ec70722_1642_1_403 p σ m)

private theorem ec70722_1642_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) ec70722_1642_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1642_1_270 p σ m) ec70722_1642_1_26 ec70722_1642_1_14 ec70722_1642_1_102 ec70722_1642_1_131 (ec70722_1642_1_412 p σ m)

private theorem ec70722_1642_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_367 p σ m (ec70722_1642_1_364 p σ m)

private theorem ec70722_1642_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_442 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec70722_1642_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_399 p σ m (ec70722_1642_1_362 p σ m)

private theorem ec70722_1642_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_450 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_1642_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_420 p σ m (ec70722_1642_1_365 p σ m)

private theorem ec70722_1642_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_8 ec70722_1642_1_129 → @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) ec70722_1642_1_8 ec70722_1642_1_180 ec70722_1642_1_129 (ec70722_1642_1_454 p σ m)

private theorem ec70722_1642_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_455 p σ m (ec70722_1642_1_369 p σ m)

private theorem ec70722_1642_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_478 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec70722_1790_1_49 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec70722_1790_1_75 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec70722_1790_1_145 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec70722_1790_1_167 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_133) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec70722_1790_1_133

private theorem ec70722_1790_1_180 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_133) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec70722_1790_1_133 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec70722_1790_1_133

private theorem ec70722_1790_1_183 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_133), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 s ec70722_1790_1_133 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec70722_1790_1_133

private theorem ec70722_1790_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_133) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec70722_1790_1_133

private theorem ec70722_1790_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_1790_1_133) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_133 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec70722_1790_1_133

private theorem ec70722_1790_1_272 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec70722_1790_1_277 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_1790_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_74)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_74)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_1790_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_74) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_1790_1_49 p ec70722_1790_1_74 ((by decide +kernel))).2

private theorem ec70722_1790_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_1790_1_74)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_1790_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_1790_1_279 p).2.1

private theorem ec70722_1790_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_1790_1_362 ec70722_1790_1_65) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_1790_1_65) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_1790_1_65) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_1790_1_362 ec70722_1790_1_65 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec70722_1790_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 ec70722_1790_1_127 ec70722_1790_1_476 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476

private theorem ec70722_1790_1_536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476

private theorem ec70722_1790_1_538 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476

private theorem ec70722_1790_1_540 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476

private theorem ec70722_1790_1_544 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_537 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_1790_1_537

private theorem ec70722_1790_1_546 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_537

private theorem ec70722_1790_1_548 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_537 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_537 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_537

private theorem ec70722_1790_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_133 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_196 (ec70722_1790_1_498 p)

private theorem ec70722_1790_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_167 (ec70722_1790_1_498 p)

private theorem ec70722_1790_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p) ec70722_1790_1_133 (ec70722_1790_1_498 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_183 (ec70722_1790_1_498 p)

private theorem ec70722_1790_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_133 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_184 (ec70722_1790_1_498 p)

private theorem ec70722_1790_1_564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516

private theorem ec70722_1790_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_553 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_553 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1790_1_553 p)

private theorem ec70722_1790_1_568 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516

private theorem ec70722_1790_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_553 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_553 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_553 p)

private theorem ec70722_1790_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516 ec70722_1790_1_73 ec70722_1790_1_516 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516

private theorem ec70722_1790_1_574 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_565 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_565 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_565

private theorem ec70722_1790_1_578 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_565 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_565 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_1790_1_565

private theorem ec70722_1790_1_613 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_187 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570

private theorem ec70722_1790_1_615 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570

private theorem ec70722_1790_1_617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 ec70722_1790_1_187 ec70722_1790_1_570 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570

private theorem ec70722_1790_1_618 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_187 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570

private theorem ec70722_1790_1_621 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_616

private theorem ec70722_1790_1_622 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_616 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_616 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_616 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_616

private theorem ec70722_1790_1_624 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_616 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_616

private theorem ec70722_1790_1_625 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_1790_1_616

private theorem ec70722_1790_1_626 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_616 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_616 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_616

private theorem ec70722_1790_1_627 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586

private theorem ec70722_1790_1_629 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583

private theorem ec70722_1790_1_630 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586

private theorem ec70722_1790_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) ec70722_1790_1_125 (ec70722_1790_1_584 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p)

private theorem ec70722_1790_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_125 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p)

private theorem ec70722_1790_1_636 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586

private theorem ec70722_1790_1_637 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 ec70722_1790_1_121 ec70722_1790_1_583 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583

private theorem ec70722_1790_1_639 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 ec70722_1790_1_109 ec70722_1790_1_586 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586

private theorem ec70722_1790_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p)

private theorem ec70722_1790_1_643 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583

private theorem ec70722_1790_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_125 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p)

private theorem ec70722_1790_1_645 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583

private theorem ec70722_1790_1_646 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_642

private theorem ec70722_1790_1_647 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_638 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_1790_1_638

private theorem ec70722_1790_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_632 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_632 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1790_1_632 p)

private theorem ec70722_1790_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_632 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_632 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_632 p)

private theorem ec70722_1790_1_650 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_642 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_1790_1_642

private theorem ec70722_1790_1_651 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_638 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_638 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_638

private theorem ec70722_1790_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_632 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_632 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_632 p)

private theorem ec70722_1790_1_653 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_638

private theorem ec70722_1790_1_656 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_77 ec70722_1790_1_607 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_662 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_703 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec70722_1790_1_512 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_1790_1_466

private theorem ec70722_1790_1_725 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_87) ec70722_1790_1_225 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70722_1790_1_87)) (Nat.mul n ec70722_1790_1_225) :=
  ec70722_1790_1_621 ec70722_1790_1_87 ec70722_1790_1_225

private theorem ec70722_1790_1_731 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_133 d) :=
  ec70722_1790_1_196 ec70722_1790_1_674

private theorem ec70722_1790_1_732 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_133 d) :=
  ec70722_1790_1_184 ec70722_1790_1_674

private theorem ec70722_1790_1_734 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674 d t :=
  ec70722_1790_1_167 ec70722_1790_1_674

private theorem ec70722_1790_1_737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674 ec70722_1790_1_133 ec70722_1790_1_674 :=
  ec70722_1790_1_183 ec70722_1790_1_674

private theorem ec70722_1790_1_741 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_738 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_738 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_738

private theorem ec70722_1790_1_742 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_738 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_1790_1_738 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_1790_1_738

private theorem ec70722_1790_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_167 (ec70722_1790_1_691 p)

private theorem ec70722_1790_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_133 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_196 (ec70722_1790_1_691 p)

private theorem ec70722_1790_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_133 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_184 (ec70722_1790_1_691 p)

private theorem ec70722_1790_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p) ec70722_1790_1_133 (ec70722_1790_1_691 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_183 (ec70722_1790_1_691 p)

private theorem ec70722_1790_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_757 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_757 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1790_1_757 p)

private theorem ec70722_1790_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_757 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_757 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_757 p)

private theorem ec70722_1790_1_839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_193 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)

private theorem ec70722_1790_1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)

private theorem ec70722_1790_1_845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_193 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)

private theorem ec70722_1790_1_846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) ec70722_1790_1_193 (ec70722_1790_1_796 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)

private theorem ec70722_1790_1_849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_843 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_843 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1790_1_843 p)

private theorem ec70722_1790_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_843 p)

private theorem ec70722_1790_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_843 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_843 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_843 p)

private theorem ec70722_1790_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_843 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_843 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_1790_1_843 p)

private theorem ec70722_1790_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_843 p)

private theorem ec70722_1790_1_903 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 ec70722_1790_1_72 ec70722_1790_1_386 :=
  ec70722_1790_1_536 ec70722_1790_1_72 ec70722_1790_1_44 ec70722_1790_1_386 ec70722_1790_1_535

private theorem ec70722_1790_1_947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p) ec70722_1790_1_76 (ec70722_1790_1_383 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_559 p ec70722_1790_1_76 (ec70722_1790_1_115 p) (ec70722_1790_1_383 p) (ec70722_1790_1_561 p)

private theorem ec70722_1790_1_967 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516 ec70722_1790_1_37 ec70722_1790_1_234 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516 ec70722_1790_1_37 ec70722_1790_1_389 ec70722_1790_1_234 ec70722_1790_1_572

private theorem ec70722_1790_1_1058 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 ec70722_1790_1_131 ec70722_1790_1_480 :=
  ec70722_1790_1_615 ec70722_1790_1_131 ec70722_1790_1_44 ec70722_1790_1_480 ec70722_1790_1_617

private theorem ec70722_1790_1_1065 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 ec70722_1790_1_55 ec70722_1790_1_521 :=
  ec70722_1790_1_627 ec70722_1790_1_55 ec70722_1790_1_48 ec70722_1790_1_521 ec70722_1790_1_639

private theorem ec70722_1790_1_1066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) ec70722_1790_1_64 (ec70722_1790_1_518 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_641 p ec70722_1790_1_64 (ec70722_1790_1_46 p) (ec70722_1790_1_518 p) (ec70722_1790_1_633 p)

private theorem ec70722_1790_1_1068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 ec70722_1790_1_66 ec70722_1790_1_513 :=
  ec70722_1790_1_629 ec70722_1790_1_66 ec70722_1790_1_40 ec70722_1790_1_513 ec70722_1790_1_637

private theorem ec70722_1790_1_1081 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 ec70722_1790_1_33 ec70722_1790_1_261 :=
  ec70722_1790_1_536 ec70722_1790_1_33 ec70722_1790_1_48 ec70722_1790_1_261 ec70722_1790_1_903

private theorem ec70722_1790_1_1082 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656

private theorem ec70722_1790_1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_498 p) ec70722_1790_1_7 ec70722_1790_1_244 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_559 p ec70722_1790_1_7 (ec70722_1790_1_46 p) ec70722_1790_1_244 (ec70722_1790_1_947 p)

private theorem ec70722_1790_1_1152 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674 ec70722_1790_1_76 ec70722_1790_1_612 :=
  ec70722_1790_1_734 ec70722_1790_1_76 ec70722_1790_1_45 ec70722_1790_1_612 ec70722_1790_1_737

private theorem ec70722_1790_1_1170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p) ec70722_1790_1_76 ec70722_1790_1_612 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_752 p ec70722_1790_1_76 (ec70722_1790_1_115 p) ec70722_1790_1_612 (ec70722_1790_1_760 p)

private theorem ec70722_1790_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_300 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)

private theorem ec70722_1790_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)

private theorem ec70722_1790_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_300 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)

private theorem ec70722_1790_1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820648800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820648800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820648800) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)

private theorem ec70722_1790_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_1193 p m t ℓ)

private theorem ec70722_1790_1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_1193 p m t ℓ)

private theorem ec70722_1790_1_1204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1193 p m t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1193 p m t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_1193 p m t ℓ)

private theorem ec70722_1790_1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1193 p m t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1193 p m t ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_1790_1_1193 p m t ℓ)

private theorem ec70722_1790_1_1220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 ec70722_1790_1_57 ec70722_1790_1_385 :=
  ec70722_1790_1_615 ec70722_1790_1_57 ec70722_1790_1_45 ec70722_1790_1_385 ec70722_1790_1_1058

private theorem ec70722_1790_1_1235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) ec70722_1790_1_2 ec70722_1790_1_257 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_641 p ec70722_1790_1_2 (ec70722_1790_1_398 p) ec70722_1790_1_257 (ec70722_1790_1_1066 p)

private theorem ec70722_1790_1_1236 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 ec70722_1790_1_18 ec70722_1790_1_235 :=
  ec70722_1790_1_627 ec70722_1790_1_18 ec70722_1790_1_389 ec70722_1790_1_235 ec70722_1790_1_1065

private theorem ec70722_1790_1_1237 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 ec70722_1790_1_29 ec70722_1790_1_230 :=
  ec70722_1790_1_629 ec70722_1790_1_29 ec70722_1790_1_389 ec70722_1790_1_230 ec70722_1790_1_1068

private theorem ec70722_1790_1_1252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) ec70722_1790_1_114 (ec70722_1790_1_605 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_840 p ec70722_1790_1_114 ec70722_1790_1_389 (ec70722_1790_1_605 p) (ec70722_1790_1_846 p)

private theorem ec70722_1790_1_1290 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 ec70722_1790_1_24 ec70722_1790_1_231 :=
  ec70722_1790_1_615 ec70722_1790_1_24 ec70722_1790_1_40 ec70722_1790_1_231 ec70722_1790_1_1220

private theorem ec70722_1790_1_1309 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 ec70722_1790_1_674 ec70722_1790_1_7 ec70722_1790_1_244 :=
  ec70722_1790_1_734 ec70722_1790_1_7 ec70722_1790_1_527 ec70722_1790_1_244 ec70722_1790_1_1152

private theorem ec70722_1790_1_1314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_1790_1_133 (ec70722_1790_1_691 p) ec70722_1790_1_7 ec70722_1790_1_244 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_752 p ec70722_1790_1_7 ec70722_1790_1_527 ec70722_1790_1_244 (ec70722_1790_1_1170 p)

private theorem ec70722_1790_1_1329 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_187 (nat_lit 1)) :=
  ec70722_1790_1_618 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec70722_1790_1_1290

private theorem ec70722_1790_1_1345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) ec70722_1790_1_69 (ec70722_1790_1_525 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_840 p ec70722_1790_1_69 ec70722_1790_1_150 (ec70722_1790_1_525 p) (ec70722_1790_1_1252 p)

private theorem ec70722_1790_1_1381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) ec70722_1790_1_13 ec70722_1790_1_246 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_840 p ec70722_1790_1_13 (ec70722_1790_1_398 p) ec70722_1790_1_246 (ec70722_1790_1_1345 p)

private theorem ec70722_1790_1_1403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p)) ec70722_1790_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_193 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_839 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520)) (ec70722_1790_1_1381 p)

private theorem ec70722_1790_1_1407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) ec70722_1790_1_254 (ec70722_1790_1_1095 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1197 p m t ℓ ec70722_1790_1_254 (ec70722_1790_1_378 p) (ec70722_1790_1_1095 p m t ℓ) (ec70722_1790_1_1194 p m t ℓ)

private theorem ec70722_1790_1_1408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ)) (ec70722_1790_1_378 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_300 ec70722_1790_1_254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1196 p m t ℓ ec70722_1790_1_254 (ec70722_1790_1_378 p) (ec70722_1790_1_1095 p m t ℓ) (ec70722_1790_1_1194 p m t ℓ)

private theorem ec70722_1790_1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) ec70722_1790_1_191 (ec70722_1790_1_1053 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1197 p m t ℓ ec70722_1790_1_191 (ec70722_1790_1_403 p) (ec70722_1790_1_1053 p m t ℓ) (ec70722_1790_1_1407 p m t ℓ)

private theorem ec70722_1790_1_1472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) ec70722_1790_1_136 (ec70722_1790_1_911 p m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1197 p m t ℓ ec70722_1790_1_136 (ec70722_1790_1_469 p t ℓ) (ec70722_1790_1_911 p m t ℓ) (ec70722_1790_1_1445 p m t ℓ)

private theorem ec70722_1790_1_1479 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_512 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (Nat.add ec70722_1790_1_271 ec70722_1790_1_367) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_512 (nat_lit 0) (ec70722_1790_1_85 ec70722_1790_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_1790_1_659) (ec70722_1790_1_662 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_659 ec70722_1790_1_271 ec70722_1790_1_367 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_659 ec70722_1790_1_179 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_659 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_87 (nat_lit 0) ec70722_1790_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_1790_1_659) (ec70722_1790_1_660 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_1790_1_1082) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_1790_1_87) ec70722_1790_1_512 ec70722_1790_1_190 ec70722_1790_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_659 ec70722_1790_1_87 ec70722_1790_1_122 (nat_lit 10000000000) (ec70722_1790_1_662 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_1790_1_1082)) (ec70722_1790_1_660 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_1790_1_512 ec70722_1790_1_87 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_1790_1_466)))

private theorem ec70722_1790_1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_68 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_512 (ec70722_1790_1_68 p) ec70722_1790_1_1479 (OAI.NumberTheory.ABC.Effective.Params.s_lo p)

private theorem ec70722_1790_1_1483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec70722_1790_1_512 (ec70722_1790_1_68 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_1790_1_1479

private theorem ec70722_1790_1_1484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_68 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec70722_1790_1_68 p) (OAI.NumberTheory.ABC.Effective.Params.X p) sx (ec70722_1790_1_1482 p)

private theorem ec70722_1790_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_1790_1_68 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_1790_1_1482 p) sx

private theorem ec70722_1790_1_1495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) ec70722_1790_1_53 ec70722_1790_1_526 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1197 p m t ℓ ec70722_1790_1_53 (ec70722_1790_1_684 p m t ℓ) ec70722_1790_1_526 (ec70722_1790_1_1472 p m t ℓ)

private theorem ec70722_1790_1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820648800) ec70722_1790_1_300 (ec70722_1790_1_1161 p m t ℓ) ec70722_1790_1_10 ec70722_1790_1_222 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1197 p m t ℓ ec70722_1790_1_10 ec70722_1790_1_389 ec70722_1790_1_222 (ec70722_1790_1_1495 p m t ℓ)

private theorem ec70722_1790_1_1590 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_616 (Nat.add ec70722_1790_1_486 ec70722_1790_1_826) (Bool.or Bool.true Bool.true) :=
  ec70722_1790_1_622 ec70722_1790_1_486 ec70722_1790_1_826 Bool.true Bool.true (ec70722_1790_1_626 ec70722_1790_1_465 Bool.true (nat_lit 12799) (ec70722_1790_1_624 ec70722_1790_1_139 ec70722_1790_1_90 ec70722_1790_1_305 ec70722_1790_1_335 (ec70722_1790_1_725 (nat_lit 69) ec70722_1790_1_1329) (ec70722_1790_1_625 ec70722_1790_1_40 ec70722_1790_1_298 (nat_lit 100) (ec70722_1790_1_613 ec70722_1790_1_24 ec70722_1790_1_40 ec70722_1790_1_231 ec70722_1790_1_1220)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec70722_1790_1_121 ec70722_1790_1_583 (Nat.add ec70722_1790_1_430 ec70722_1790_1_453) ec70722_1790_1_139 ec70722_1790_1_90 (Nat.mul (nat_lit 69) ec70722_1790_1_168) (Nat.mul (nat_lit 100) ec70722_1790_1_285) (ec70722_1790_1_650 ec70722_1790_1_87 ec70722_1790_1_168 (nat_lit 69) (ec70722_1790_1_643 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70722_1790_1_1237)) (ec70722_1790_1_646 ec70722_1790_1_40 ec70722_1790_1_285 (nat_lit 100) (ec70722_1790_1_645 ec70722_1790_1_66 ec70722_1790_1_40 ec70722_1790_1_513 ec70722_1790_1_637)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_642 ec70722_1790_1_430 ec70722_1790_1_453 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_642 ec70722_1790_1_139 ec70722_1790_1_408 ec70722_1790_1_245 ec70722_1790_1_288 (ec70722_1790_1_646 ec70722_1790_1_87 ec70722_1790_1_202 (nat_lit 69) (ec70722_1790_1_645 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70722_1790_1_1237)) (ec70722_1790_1_650 ec70722_1790_1_389 ec70722_1790_1_236 (nat_lit 100) (ec70722_1790_1_643 ec70722_1790_1_29 ec70722_1790_1_389 ec70722_1790_1_230 ec70722_1790_1_1068)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_642 ec70722_1790_1_436 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_642 ec70722_1790_1_389 ec70722_1790_1_40 ec70722_1790_1_237 ec70722_1790_1_297 (ec70722_1790_1_645 ec70722_1790_1_29 ec70722_1790_1_389 ec70722_1790_1_230 ec70722_1790_1_1068) (ec70722_1790_1_643 ec70722_1790_1_66 ec70722_1790_1_40 ec70722_1790_1_513 ec70722_1790_1_637) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec70722_1790_1_622 ec70722_1790_1_510 ec70722_1790_1_604 Bool.true Bool.false (ec70722_1790_1_626 ec70722_1790_1_496 Bool.true (nat_lit 99) (ec70722_1790_1_624 ec70722_1790_1_153 ec70722_1790_1_80 ec70722_1790_1_290 ec70722_1790_1_376 (ec70722_1790_1_725 (nat_lit 20493) ec70722_1790_1_1329) (ec70722_1790_1_625 ec70722_1790_1_44 ec70722_1790_1_357 (nat_lit 1280) (ec70722_1790_1_613 ec70722_1790_1_131 ec70722_1790_1_44 ec70722_1790_1_480 ec70722_1790_1_617)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec70722_1790_1_127 ec70722_1790_1_476 (Nat.add ec70722_1790_1_454 ec70722_1790_1_474) ec70722_1790_1_153 ec70722_1790_1_80 (Nat.mul (nat_lit 20493) ec70722_1790_1_169) (Nat.mul (nat_lit 1280) ec70722_1790_1_283) (ec70722_1790_1_544 ec70722_1790_1_87 ec70722_1790_1_169 (nat_lit 20493) (ec70722_1790_1_538 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec70722_1790_1_1081)) (ec70722_1790_1_546 ec70722_1790_1_44 ec70722_1790_1_283 (nat_lit 1280) (ec70722_1790_1_540 ec70722_1790_1_72 ec70722_1790_1_44 ec70722_1790_1_386 ec70722_1790_1_535)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_537 ec70722_1790_1_454 ec70722_1790_1_474 Bool.true Bool.false (ec70722_1790_1_548 ec70722_1790_1_439 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_537 ec70722_1790_1_153 ec70722_1790_1_83 ec70722_1790_1_218 ec70722_1790_1_306 (ec70722_1790_1_546 ec70722_1790_1_87 ec70722_1790_1_194 (nat_lit 20493) (ec70722_1790_1_540 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec70722_1790_1_1081)) (ec70722_1790_1_544 ec70722_1790_1_48 ec70722_1790_1_248 (nat_lit 12800) (ec70722_1790_1_538 ec70722_1790_1_33 ec70722_1790_1_48 ec70722_1790_1_261 ec70722_1790_1_903)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec70722_1790_1_109 ec70722_1790_1_586 (Nat.add ec70722_1790_1_456 ec70722_1790_1_485) ec70722_1790_1_153 ec70722_1790_1_83 (Nat.mul (nat_lit 20493) ec70722_1790_1_206) (Nat.mul (nat_lit 12800) ec70722_1790_1_286) (ec70722_1790_1_647 ec70722_1790_1_87 ec70722_1790_1_206 (nat_lit 20493) (ec70722_1790_1_636 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70722_1790_1_1236)) (ec70722_1790_1_653 ec70722_1790_1_48 ec70722_1790_1_286 (nat_lit 12800) (ec70722_1790_1_630 ec70722_1790_1_55 ec70722_1790_1_48 ec70722_1790_1_521 ec70722_1790_1_639)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_638 ec70722_1790_1_456 ec70722_1790_1_485 Bool.true Bool.false (ec70722_1790_1_651 ec70722_1790_1_431 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_638 ec70722_1790_1_139 ec70722_1790_1_408 ec70722_1790_1_258 ec70722_1790_1_280 (ec70722_1790_1_653 ec70722_1790_1_87 ec70722_1790_1_173 (nat_lit 69) (ec70722_1790_1_630 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70722_1790_1_1236)) (ec70722_1790_1_647 ec70722_1790_1_389 ec70722_1790_1_256 (nat_lit 100) (ec70722_1790_1_636 ec70722_1790_1_18 ec70722_1790_1_389 ec70722_1790_1_235 ec70722_1790_1_1065)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec70722_1790_1_651 ec70722_1790_1_461 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec70722_1790_1_638 ec70722_1790_1_415 ec70722_1790_1_86 ec70722_1790_1_299 ec70722_1790_1_339 (ec70722_1790_1_653 ec70722_1790_1_389 ec70722_1790_1_233 (nat_lit 594) (ec70722_1790_1_630 ec70722_1790_1_18 ec70722_1790_1_389 ec70722_1790_1_235 ec70722_1790_1_1065)) (ec70722_1790_1_647 ec70722_1790_1_48 ec70722_1790_1_294 (nat_lit 256) (ec70722_1790_1_636 ec70722_1790_1_55 ec70722_1790_1_48 ec70722_1790_1_521 ec70722_1790_1_639)) ec70722_1790_1_277)))))) (ec70722_1790_1_548 ec70722_1790_1_449 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_537 ec70722_1790_1_99 ec70722_1790_1_44 ec70722_1790_1_303 ec70722_1790_1_281 (ec70722_1790_1_546 ec70722_1790_1_48 ec70722_1790_1_265 (nat_lit 10) (ec70722_1790_1_540 ec70722_1790_1_33 ec70722_1790_1_48 ec70722_1790_1_261 ec70722_1790_1_903)) (ec70722_1790_1_538 ec70722_1790_1_72 ec70722_1790_1_44 ec70722_1790_1_386 ec70722_1790_1_535) ec70722_1790_1_145)))))) (ec70722_1790_1_626 ec70722_1790_1_591 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_616 ec70722_1790_1_227 ec70722_1790_1_45 ec70722_1790_1_493 ec70722_1790_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec70722_1790_1_616 ec70722_1790_1_91 ec70722_1790_1_44 ec70722_1790_1_324 ec70722_1790_1_354 (ec70722_1790_1_621 ec70722_1790_1_40 ec70722_1790_1_311 (nat_lit 10) (ec70722_1790_1_618 ec70722_1790_1_24 ec70722_1790_1_40 ec70722_1790_1_231 ec70722_1790_1_1220)) (ec70722_1790_1_618 ec70722_1790_1_131 ec70722_1790_1_44 ec70722_1790_1_480 ec70722_1790_1_617)) (ec70722_1790_1_613 ec70722_1790_1_57 ec70722_1790_1_45 ec70722_1790_1_385 ec70722_1790_1_1058) ec70722_1790_1_272)))

private theorem ec70722_1790_1_1595 :
    @LT.lt Real Real.instLT ec70722_1790_1_154 ec70722_1790_1_96 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec70722_1790_1_187 ec70722_1790_1_570 (Nat.add ec70722_1790_1_486 ec70722_1790_1_826) ec70722_1790_1_154 ec70722_1790_1_96 (Nat.mul (nat_lit 5865) ec70722_1790_1_252) (Nat.mul (nat_lit 256) ec70722_1790_1_341) (ec70722_1790_1_625 ec70722_1790_1_87 ec70722_1790_1_252 (nat_lit 5865) (ec70722_1790_1_613 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec70722_1790_1_1290)) (ec70722_1790_1_621 ec70722_1790_1_45 ec70722_1790_1_341 (nat_lit 256) (ec70722_1790_1_618 ec70722_1790_1_57 ec70722_1790_1_45 ec70722_1790_1_385 ec70722_1790_1_1058)) (nat_lit 499) ((by decide +kernel)) ec70722_1790_1_1590

private theorem ec70722_1790_1_1609 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_738 (Nat.add ec70722_1790_1_224 ec70722_1790_1_323) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_738 ec70722_1790_1_154 ec70722_1790_1_96 ec70722_1790_1_224 ec70722_1790_1_323 (ec70722_1790_1_741 ec70722_1790_1_87 ec70722_1790_1_165 (nat_lit 5865) (ec70722_1790_1_731 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec70722_1790_1_1309)) (ec70722_1790_1_742 ec70722_1790_1_45 ec70722_1790_1_295 (nat_lit 256) (ec70722_1790_1_732 ec70722_1790_1_76 ec70722_1790_1_45 ec70722_1790_1_612 ec70722_1790_1_737)) ec70722_1790_1_1595

private theorem ec70722_1790_1_1612 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_738 ec70722_1790_1_458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_738 (Nat.add ec70722_1790_1_451 ec70722_1790_1_458) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_738 ec70722_1790_1_451 ec70722_1790_1_458 Bool.true Bool.false ec70722_1790_1_1609

private theorem ec70722_1790_1_1617 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_1790_1_738 (Nat.add ec70722_1790_1_451 ec70722_1790_1_458) (Bool.or Bool.true Bool.false) :=
  ec70722_1790_1_1612 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_738 ec70722_1790_1_433 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_738 ec70722_1790_1_45 ec70722_1790_1_527 ec70722_1790_1_301 ec70722_1790_1_223 (ec70722_1790_1_731 ec70722_1790_1_76 ec70722_1790_1_45 ec70722_1790_1_612 ec70722_1790_1_737) (ec70722_1790_1_732 ec70722_1790_1_7 ec70722_1790_1_527 ec70722_1790_1_244 ec70722_1790_1_1152) ec70722_1790_1_703))

private theorem ec70722_1790_1_1621 :
    @LT.lt Real Real.instLT ec70722_1790_1_154 ec70722_1790_1_539 :=
  ec70722_1790_1_180 ec70722_1790_1_674 ec70722_1790_1_623 ec70722_1790_1_154 ec70722_1790_1_539 ec70722_1790_1_247 ec70722_1790_1_314 (ec70722_1790_1_742 ec70722_1790_1_87 ec70722_1790_1_203 (nat_lit 5865) (ec70722_1790_1_732 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec70722_1790_1_1309)) (ec70722_1790_1_741 ec70722_1790_1_527 ec70722_1790_1_264 (nat_lit 256) (ec70722_1790_1_731 ec70722_1790_1_7 ec70722_1790_1_527 ec70722_1790_1_244 ec70722_1790_1_1152)) (nat_lit 0) ((by decide +kernel)) ec70722_1790_1_1617

private theorem ec70722_1790_1_1625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_757 p) (Nat.add ec70722_1790_1_224 ec70722_1790_1_310) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_1790_1_757 p) ec70722_1790_1_154 ec70722_1790_1_539 ec70722_1790_1_224 ec70722_1790_1_310 (ec70722_1790_1_767 p ec70722_1790_1_87 ec70722_1790_1_165 (nat_lit 5865) (ec70722_1790_1_756 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_1790_1_1314 p))) (ec70722_1790_1_766 p ec70722_1790_1_527 ec70722_1790_1_223 (nat_lit 256) (ec70722_1790_1_759 p ec70722_1790_1_7 ec70722_1790_1_527 ec70722_1790_1_244 (ec70722_1790_1_1170 p))) ec70722_1790_1_1621

private theorem ec70722_1790_1_1628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_757 p) ec70722_1790_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_757 p) (Nat.add ec70722_1790_1_435 ec70722_1790_1_452) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_757 p) ec70722_1790_1_435 ec70722_1790_1_452 Bool.true Bool.false (ec70722_1790_1_1625 p)

private theorem ec70722_1790_1_1639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_757 p) (Nat.add ec70722_1790_1_435 ec70722_1790_1_452) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_1628 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_757 p) ec70722_1790_1_432 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_757 p) ec70722_1790_1_527 (ec70722_1790_1_115 p) ec70722_1790_1_264 ec70722_1790_1_295 (ec70722_1790_1_756 p ec70722_1790_1_7 ec70722_1790_1_527 ec70722_1790_1_244 (ec70722_1790_1_1170 p)) (ec70722_1790_1_759 p ec70722_1790_1_76 (ec70722_1790_1_115 p) ec70722_1790_1_612 (ec70722_1790_1_760 p)) (ec70722_1790_1_1483 p)))

private theorem ec70722_1790_1_1643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec70722_1790_1_154 (ec70722_1790_1_178 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_1790_1_180 (ec70722_1790_1_691 p) (Nat.add ec70722_1790_1_435 ec70722_1790_1_452) ec70722_1790_1_154 (ec70722_1790_1_178 p) ec70722_1790_1_247 (Nat.mul (nat_lit 256) ec70722_1790_1_301) (ec70722_1790_1_766 p ec70722_1790_1_87 ec70722_1790_1_203 (nat_lit 5865) (ec70722_1790_1_759 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_1790_1_1314 p))) (ec70722_1790_1_767 p (ec70722_1790_1_115 p) ec70722_1790_1_301 (nat_lit 256) (ec70722_1790_1_756 p ec70722_1790_1_76 (ec70722_1790_1_115 p) ec70722_1790_1_612 (ec70722_1790_1_760 p))) (nat_lit 0) ((by decide +kernel)) (ec70722_1790_1_1639 p)

private theorem ec70722_1790_1_1645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_553 p) (Nat.add ec70722_1790_1_224 ec70722_1790_1_323) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_1790_1_553 p) ec70722_1790_1_154 (ec70722_1790_1_178 p) ec70722_1790_1_224 ec70722_1790_1_323 (ec70722_1790_1_571 p ec70722_1790_1_87 ec70722_1790_1_165 (nat_lit 5865) (ec70722_1790_1_558 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_1790_1_1091 p))) (ec70722_1790_1_567 p (ec70722_1790_1_115 p) ec70722_1790_1_295 (nat_lit 256) (ec70722_1790_1_563 p ec70722_1790_1_76 (ec70722_1790_1_115 p) (ec70722_1790_1_383 p) (ec70722_1790_1_561 p))) (ec70722_1790_1_1643 p)

private theorem ec70722_1790_1_1646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_553 p) ec70722_1790_1_458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_553 p) (Nat.add ec70722_1790_1_451 ec70722_1790_1_458) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_553 p) ec70722_1790_1_451 ec70722_1790_1_458 Bool.true Bool.false (ec70722_1790_1_1645 p)

private theorem ec70722_1790_1_1658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_553 p) (Nat.add ec70722_1790_1_451 ec70722_1790_1_458) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_1646 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_553 p) ec70722_1790_1_433 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_553 p) (ec70722_1790_1_115 p) (ec70722_1790_1_46 p) ec70722_1790_1_301 ec70722_1790_1_223 (ec70722_1790_1_558 p ec70722_1790_1_76 (ec70722_1790_1_115 p) (ec70722_1790_1_383 p) (ec70722_1790_1_561 p)) (ec70722_1790_1_563 p ec70722_1790_1_7 (ec70722_1790_1_46 p) ec70722_1790_1_244 (ec70722_1790_1_947 p)) (ec70722_1790_1_1484 p sx)))

private theorem ec70722_1790_1_1662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_1790_1_154 (ec70722_1790_1_93 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_180 (ec70722_1790_1_498 p) ec70722_1790_1_623 ec70722_1790_1_154 (ec70722_1790_1_93 p) ec70722_1790_1_247 ec70722_1790_1_314 (ec70722_1790_1_567 p ec70722_1790_1_87 ec70722_1790_1_203 (nat_lit 5865) (ec70722_1790_1_563 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_1790_1_1091 p))) (ec70722_1790_1_571 p (ec70722_1790_1_46 p) ec70722_1790_1_264 (nat_lit 256) (ec70722_1790_1_558 p ec70722_1790_1_7 (ec70722_1790_1_46 p) ec70722_1790_1_244 (ec70722_1790_1_947 p))) (nat_lit 0) ((by decide +kernel)) (ec70722_1790_1_1658 p sx)

private theorem ec70722_1790_1_1667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_632 p) (Nat.add ec70722_1790_1_260 ec70722_1790_1_325) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_1790_1_632 p) ec70722_1790_1_154 (ec70722_1790_1_93 p) ec70722_1790_1_260 ec70722_1790_1_325 (ec70722_1790_1_652 p ec70722_1790_1_87 ec70722_1790_1_201 (nat_lit 5865) (ec70722_1790_1_634 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992)) (ec70722_1790_1_1235 p))) (ec70722_1790_1_648 p (ec70722_1790_1_46 p) ec70722_1790_1_309 (nat_lit 256) (ec70722_1790_1_644 p ec70722_1790_1_64 (ec70722_1790_1_46 p) (ec70722_1790_1_518 p) (ec70722_1790_1_633 p))) (ec70722_1790_1_1662 p sx)

private theorem ec70722_1790_1_1668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_632 p) (Nat.mul (Nat.succ (nat_lit 1)) ec70722_1790_1_446) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_649 p ec70722_1790_1_446 Bool.true (nat_lit 1) (ec70722_1790_1_1667 p sx)

private theorem ec70722_1790_1_1669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_632 p) ec70722_1790_1_473 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_632 p) (Nat.add ec70722_1790_1_471 ec70722_1790_1_473) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_632 p) ec70722_1790_1_471 ec70722_1790_1_473 Bool.true Bool.false (ec70722_1790_1_1668 p sx)

private theorem ec70722_1790_1_1676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_632 p) (Nat.add ec70722_1790_1_471 ec70722_1790_1_473) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_1669 p sx (ec70722_1790_1_649 p ec70722_1790_1_448 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1790_1_632 p) (ec70722_1790_1_82 p) (ec70722_1790_1_398 p) ec70722_1790_1_330 ec70722_1790_1_259 (ec70722_1790_1_652 p (ec70722_1790_1_46 p) ec70722_1790_1_304 (nat_lit 2) (ec70722_1790_1_634 p ec70722_1790_1_64 (ec70722_1790_1_46 p) (ec70722_1790_1_518 p) (ec70722_1790_1_633 p))) (ec70722_1790_1_644 p ec70722_1790_1_2 (ec70722_1790_1_398 p) ec70722_1790_1_257 (ec70722_1790_1_1066 p)) (ec70722_1790_1_317 p)))

private theorem ec70722_1790_1_1687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_1790_1_154 (ec70722_1790_1_413 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 49992) ec70722_1790_1_125 (ec70722_1790_1_584 p) (Nat.add ec70722_1790_1_471 ec70722_1790_1_473) ec70722_1790_1_154 (ec70722_1790_1_413 p) (Nat.mul (nat_lit 5865) ec70722_1790_1_172) (Nat.mul (nat_lit 128) ec70722_1790_1_249) (ec70722_1790_1_648 p ec70722_1790_1_87 ec70722_1790_1_172 (nat_lit 5865) (ec70722_1790_1_644 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992)) (ec70722_1790_1_1235 p))) (ec70722_1790_1_652 p (ec70722_1790_1_398 p) ec70722_1790_1_249 (nat_lit 128) (ec70722_1790_1_634 p ec70722_1790_1_2 (ec70722_1790_1_398 p) ec70722_1790_1_257 (ec70722_1790_1_1066 p))) (nat_lit 1) ((by decide +kernel)) (ec70722_1790_1_1676 p sx)

private theorem ec70722_1790_1_1694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.add ec70722_1790_1_289 ec70722_1790_1_336) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_852 p ec70722_1790_1_154 (ec70722_1790_1_413 p) ec70722_1790_1_289 ec70722_1790_1_336 (ec70722_1790_1_851 p ec70722_1790_1_87 ec70722_1790_1_240 (nat_lit 5865) (ec70722_1790_1_845 p (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520)) (ec70722_1790_1_1381 p))) (ec70722_1790_1_849 p (ec70722_1790_1_398 p) ec70722_1790_1_296 (nat_lit 128) (ec70722_1790_1_839 p ec70722_1790_1_13 (ec70722_1790_1_398 p) ec70722_1790_1_246 (ec70722_1790_1_1345 p))) (ec70722_1790_1_1687 p sx)

private theorem ec70722_1790_1_1695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.mul (Nat.succ (nat_lit 9)) ec70722_1790_1_467) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_853 p ec70722_1790_1_467 Bool.true (nat_lit 9) (ec70722_1790_1_1694 p sx)

private theorem ec70722_1790_1_1696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) ec70722_1790_1_343 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.add ec70722_1790_1_488 ec70722_1790_1_343) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_850 p ec70722_1790_1_488 ec70722_1790_1_343 Bool.true Bool.true (ec70722_1790_1_1695 p sx)

private theorem ec70722_1790_1_1706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.add ec70722_1790_1_488 ec70722_1790_1_343) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_1696 p sx (ec70722_1790_1_853 p ec70722_1790_1_284 Bool.true (nat_lit 1305) (ec70722_1790_1_852 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_87 (nat_lit 0) ec70722_1790_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_1790_1_843 p)) (ec70722_1790_1_1403 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec70722_1790_1_1724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_843 p) (Nat.add ec70722_1790_1_631 ec70722_1790_1_590) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_1790_1_850 p ec70722_1790_1_631 ec70722_1790_1_590 Bool.true Bool.true (ec70722_1790_1_850 p ec70722_1790_1_382 ec70722_1790_1_511 Bool.false Bool.true (ec70722_1790_1_853 p ec70722_1790_1_350 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_843 p) ec70722_1790_1_150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_338 (nat_lit 0) (ec70722_1790_1_845 p ec70722_1790_1_69 ec70722_1790_1_150 (ec70722_1790_1_525 p) (ec70722_1790_1_1252 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_1790_1_843 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec70722_1790_1_150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec70722_1790_1_853 p ec70722_1790_1_497 Bool.true (nat_lit 8191) (ec70722_1790_1_852 p ec70722_1790_1_410 ec70722_1790_1_141 ec70722_1790_1_371 ec70722_1790_1_312 (ec70722_1790_1_851 p ec70722_1790_1_389 ec70722_1790_1_349 (nat_lit 10) (ec70722_1790_1_845 p ec70722_1790_1_114 ec70722_1790_1_389 (ec70722_1790_1_605 p) (ec70722_1790_1_846 p))) (ec70722_1790_1_849 p ec70722_1790_1_87 ec70722_1790_1_220 (nat_lit 7) (ec70722_1790_1_1403 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec70722_1790_1_73 ec70722_1790_1_516 (Nat.add ec70722_1790_1_251 ec70722_1790_1_174) ec70722_1790_1_410 ec70722_1790_1_141 (Nat.mul (nat_lit 10) ec70722_1790_1_163) (Nat.mul (nat_lit 7) ec70722_1790_1_126) (ec70722_1790_1_578 ec70722_1790_1_389 ec70722_1790_1_163 (nat_lit 10) (ec70722_1790_1_568 ec70722_1790_1_37 ec70722_1790_1_389 ec70722_1790_1_234 ec70722_1790_1_572)) (ec70722_1790_1_574 ec70722_1790_1_87 ec70722_1790_1_126 (nat_lit 7) (ec70722_1790_1_564 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70722_1790_1_967)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_565 ec70722_1790_1_408 ec70722_1790_1_162 ec70722_1790_1_251 ec70722_1790_1_174 (ec70722_1790_1_574 ec70722_1790_1_389 ec70722_1790_1_197 (nat_lit 100) (ec70722_1790_1_564 ec70722_1790_1_37 ec70722_1790_1_389 ec70722_1790_1_234 ec70722_1790_1_572)) (ec70722_1790_1_578 ec70722_1790_1_87 ec70722_1790_1_130 (nat_lit 70) (ec70722_1790_1_568 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70722_1790_1_967)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec70722_1790_1_1706 p sx)

private theorem ec70722_1790_1_1730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_1790_1_487 (ec70722_1790_1_398 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 572520) ec70722_1790_1_193 (ec70722_1790_1_796 p) (Nat.add ec70722_1790_1_631 ec70722_1790_1_590) ec70722_1790_1_487 (ec70722_1790_1_398 p) (Nat.add ec70722_1790_1_332 ec70722_1790_1_373) (ec70722_1790_1_211 ec70722_1790_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_1790_1_843 p) ec70722_1790_1_150 ec70722_1790_1_416 ec70722_1790_1_332 ec70722_1790_1_373 (ec70722_1790_1_839 p ec70722_1790_1_69 ec70722_1790_1_150 (ec70722_1790_1_525 p) (ec70722_1790_1_1252 p)) (ec70722_1790_1_849 p ec70722_1790_1_389 ec70722_1790_1_356 (nat_lit 64) (ec70722_1790_1_839 p ec70722_1790_1_114 ec70722_1790_1_389 (ec70722_1790_1_605 p) (ec70722_1790_1_846 p)))) (ec70722_1790_1_845 p ec70722_1790_1_13 (ec70722_1790_1_398 p) ec70722_1790_1_246 (ec70722_1790_1_1345 p)) (nat_lit 1279) ((by decide +kernel)) (ec70722_1790_1_1724 p sx)

private theorem ec70722_1790_1_1741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_1790_1_378 p) ec70722_1790_1_156 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_1790_1_378 p) ec70722_1790_1_156) (ec70722_1790_1_398 p) ec70722_1790_1_487 (ec70722_1790_1_75 (nat_lit 64) (ec70722_1790_1_378 p) ec70722_1790_1_87 ((ec70722_1790_1_279 p).1 (ec70722_1790_1_1485 p sx))) (ec70722_1790_1_1730 p sx)

private theorem ec70722_1790_1_1742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_1790_1_156 (ec70722_1790_1_378 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec70722_1790_1_378 p) ec70722_1790_1_156 (ec70722_1790_1_1741 p sx)

private theorem ec70722_1790_1_1763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) (Nat.add ec70722_1790_1_358 ec70722_1790_1_438) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1205 p m t ℓ ec70722_1790_1_156 (ec70722_1790_1_378 p) ec70722_1790_1_358 ec70722_1790_1_438 (ec70722_1790_1_1204 p m t ℓ ec70722_1790_1_87 ec70722_1790_1_340 (nat_lit 18446744073709551616) (ec70722_1790_1_1192 p m t ℓ (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820648800)) (ec70722_1790_1_1543 p m t ℓ))) (ec70722_1790_1_1408 p m t ℓ) (ec70722_1790_1_1742 p sx)

private theorem ec70722_1790_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) (Nat.mul (Nat.succ (nat_lit 99)) ec70722_1790_1_557) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1199 p m t ℓ ec70722_1790_1_557 Bool.true (nat_lit 99) (ec70722_1790_1_1763 p m sx t ℓ)

private theorem ec70722_1790_1_1767_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) ec70722_1790_1_922 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1193 p m t ℓ) (Nat.add ec70722_1790_1_579 ec70722_1790_1_922) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1198 p m t ℓ ec70722_1790_1_579 ec70722_1790_1_922 Bool.true Bool.false (ec70722_1790_1_1766 p m sx t ℓ)

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_1767_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_1767_q842_oai
