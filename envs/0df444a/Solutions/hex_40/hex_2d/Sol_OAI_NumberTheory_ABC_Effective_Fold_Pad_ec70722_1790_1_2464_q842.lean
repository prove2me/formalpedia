-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2464_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:47.440624+00:00
-- url     : https://prove2.me/submissions/81c270f2-bcea-4773-9bbd-b3c9a26981d6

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
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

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

private theorem ec70722_1642_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1642_1_270 p σ m)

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

private theorem ec70722_1642_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_30 ec70722_1642_1_79 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_19 ec70722_1642_1_58 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_5 ec70722_1642_1_35 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_5 ec70722_1642_1_25 ec70722_1642_1_35 (ec70722_1642_1_388 p σ m)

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

private theorem ec70722_1790_1_145 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec70722_1790_1_272 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec70722_1790_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_1790_1_362 ec70722_1790_1_65) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_1790_1_65) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_1790_1_65) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_1790_1_362 ec70722_1790_1_65 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec70722_1790_1_656 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_77 ec70722_1790_1_607 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_662 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607

private theorem ec70722_1790_1_1082 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656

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

private theorem ec70722_1790_1_1519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)

private theorem ec70722_1790_1_1520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_673 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)

private theorem ec70722_1790_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)

private theorem ec70722_1790_1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17549758354036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17549758354036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17549758354036) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_673 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)

private theorem ec70722_1790_1_1524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_1521 p σ m ν t ℓ)

private theorem ec70722_1790_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1790_1_1521 p σ m ν t ℓ)

private theorem ec70722_1790_1_1528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1790_1_1521 p σ m ν t ℓ)

private theorem ec70722_1790_1_1529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_1521 p σ m ν t ℓ)

private theorem ec70722_1790_1_1532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_1521 p σ m ν t ℓ)

private theorem ec70722_1790_1_1533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_1521 p σ m ν t ℓ)

private theorem ec70722_1790_1_1583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_670 (ec70722_1790_1_1497 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_670 ec70722_1790_1_48 (ec70722_1790_1_1497 p σ m ν t ℓ) (ec70722_1790_1_1522 p σ m ν t ℓ)

private theorem ec70722_1790_1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_665 (ec70722_1790_1_1491 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_665 ec70722_1790_1_41 (ec70722_1790_1_1491 p σ m ν t ℓ) (ec70722_1790_1_1583 p σ m ν t ℓ)

private theorem ec70722_1790_1_1589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) ec70722_1790_1_44 ec70722_1790_1_758 → @Eq Real ec70722_1790_1_44 ec70722_1790_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1004 ec70722_1790_1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1527 p σ m ν t ℓ ec70722_1790_1_99 ec70722_1790_1_44 ec70722_1790_1_1004 ec70722_1790_1_758 (ec70722_1790_1_1524 p σ m ν t ℓ ec70722_1790_1_48 ec70722_1790_1_1000 (nat_lit 10) (ec70722_1790_1_1520 p σ m ν t ℓ ec70722_1790_1_670 ec70722_1790_1_48 (ec70722_1790_1_1497 p σ m ν t ℓ) (ec70722_1790_1_1522 p σ m ν t ℓ)))

private theorem ec70722_1790_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_663 (ec70722_1790_1_1488 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_663 (ec70722_1790_1_98 m) (ec70722_1790_1_1488 p σ m ν t ℓ) (ec70722_1790_1_1588 p σ m ν t ℓ)

private theorem ec70722_1790_1_1637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_640 (ec70722_1790_1_1481 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_640 ec70722_1790_1_39 (ec70722_1790_1_1481 p σ m ν t ℓ) (ec70722_1790_1_1619 p σ m ν t ℓ)

private theorem ec70722_1790_1_1650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_620 (ec70722_1790_1_1477 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_620 ec70722_1790_1_40 (ec70722_1790_1_1477 p σ m ν t ℓ) (ec70722_1790_1_1637 p σ m ν t ℓ)

private theorem ec70722_1790_1_1652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_673 ec70722_1790_1_620) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1520 p σ m ν t ℓ ec70722_1790_1_620 ec70722_1790_1_40 (ec70722_1790_1_1477 p σ m ν t ℓ) (ec70722_1790_1_1637 p σ m ν t ℓ)

private theorem ec70722_1790_1_1663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1790_1_40)) (Nat.mul (nat_lit 10) ec70722_1790_1_956) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1524 p σ m ν t ℓ ec70722_1790_1_40 ec70722_1790_1_956 (nat_lit 10) (ec70722_1790_1_1652 p σ m ν t ℓ)

private theorem ec70722_1790_1_1673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) (ec70722_1790_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_673 ec70722_1790_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1523 p σ m ν t ℓ ec70722_1790_1_610 (ec70722_1790_1_115 p) (ec70722_1790_1_1474 p σ m ν t ℓ) (ec70722_1790_1_1650 p σ m ν t ℓ)

private theorem ec70722_1790_1_1674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_1790_1_115 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_673 ec70722_1790_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1520 p σ m ν t ℓ ec70722_1790_1_610 (ec70722_1790_1_115 p) (ec70722_1790_1_1474 p σ m ν t ℓ) (ec70722_1790_1_1650 p σ m ν t ℓ)

private theorem ec70722_1790_1_1675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_610 (ec70722_1790_1_1474 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_610 (ec70722_1790_1_115 p) (ec70722_1790_1_1474 p σ m ν t ℓ) (ec70722_1790_1_1650 p σ m ν t ℓ)

private theorem ec70722_1790_1_1681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_44) ec70722_1790_1_763 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_91 ec70722_1790_1_44)) (Nat.add ec70722_1790_1_973 ec70722_1790_1_763) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1528 p σ m ν t ℓ ec70722_1790_1_91 ec70722_1790_1_44 ec70722_1790_1_973 ec70722_1790_1_763 (ec70722_1790_1_1663 p σ m ν t ℓ)

private theorem ec70722_1790_1_1693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (ec70722_1790_1_46 p) ec70722_1790_1_920 → @LE.le Real Real.instLE (ec70722_1790_1_115 p) (ec70722_1790_1_46 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_953 ec70722_1790_1_920) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1533 p σ m ν t ℓ (ec70722_1790_1_115 p) (ec70722_1790_1_46 p) ec70722_1790_1_953 ec70722_1790_1_920 (ec70722_1790_1_1674 p σ m ν t ℓ)

private theorem ec70722_1790_1_1703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_595 (ec70722_1790_1_1470 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_595 (ec70722_1790_1_100 ν) (ec70722_1790_1_1470 p σ m ν t ℓ) (ec70722_1790_1_1675 p σ m ν t ℓ)

private theorem ec70722_1790_1_1721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_588 (ec70722_1790_1_1464 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_588 (ec70722_1790_1_489 m) (ec70722_1790_1_1464 p σ m ν t ℓ) (ec70722_1790_1_1703 p σ m ν t ℓ)

private theorem ec70722_1790_1_1738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) (ec70722_1790_1_46 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_673 ec70722_1790_1_582) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1523 p σ m ν t ℓ ec70722_1790_1_582 (ec70722_1790_1_46 p) (ec70722_1790_1_1460 p σ m ν t ℓ) (ec70722_1790_1_1721 p σ m ν t ℓ)

private theorem ec70722_1790_1_1739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_582 (ec70722_1790_1_1460 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_582 (ec70722_1790_1_46 p) (ec70722_1790_1_1460 p σ m ν t ℓ) (ec70722_1790_1_1721 p σ m ν t ℓ)

private theorem ec70722_1790_1_1757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_576 (ec70722_1790_1_1456 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_576 ec70722_1790_1_47 (ec70722_1790_1_1456 p σ m ν t ℓ) (ec70722_1790_1_1739 p σ m ν t ℓ)

private theorem ec70722_1790_1_1774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_554 (ec70722_1790_1_1453 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_554 (ec70722_1790_1_425 p) (ec70722_1790_1_1453 p σ m ν t ℓ) (ec70722_1790_1_1757 p σ m ν t ℓ)

private theorem ec70722_1790_1_1793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_545 (ec70722_1790_1_1447 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_545 (ec70722_1790_1_380 σ) (ec70722_1790_1_1447 p σ m ν t ℓ) (ec70722_1790_1_1774 p σ m ν t ℓ)

private theorem ec70722_1790_1_1808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_532 (ec70722_1790_1_1442 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_532 (ec70722_1790_1_392 p) (ec70722_1790_1_1442 p σ m ν t ℓ) (ec70722_1790_1_1793 p σ m ν t ℓ)

private theorem ec70722_1790_1_1824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_514 (ec70722_1790_1_1433 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_514 (ec70722_1790_1_427 p) (ec70722_1790_1_1433 p σ m ν t ℓ) (ec70722_1790_1_1808 p σ m ν t ℓ)

private theorem ec70722_1790_1_1838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_506 (ec70722_1790_1_1424 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_506 (ec70722_1790_1_692 p m t ℓ) (ec70722_1790_1_1424 p σ m ν t ℓ) (ec70722_1790_1_1824 p σ m ν t ℓ)

private theorem ec70722_1790_1_1850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_492 (ec70722_1790_1_1418 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_492 (ec70722_1790_1_555 m ν) (ec70722_1790_1_1418 p σ m ν t ℓ) (ec70722_1790_1_1838 p σ m ν t ℓ)

private theorem ec70722_1790_1_1867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_479 (ec70722_1790_1_1406 p σ m t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_479 (ec70722_1790_1_938 p m ν t ℓ) (ec70722_1790_1_1406 p σ m t ℓ) (ec70722_1790_1_1850 p σ m ν t ℓ)

private theorem ec70722_1790_1_1879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (ec70722_1790_1_115 p) (ec70722_1790_1_46 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_953 ec70722_1790_1_920) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1693 p σ m ν t ℓ (ec70722_1790_1_1738 p σ m ν t ℓ)

private theorem ec70722_1790_1_1886 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_463 (ec70722_1790_1_1389 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_463 (ec70722_1790_1_684 p m t ℓ) (ec70722_1790_1_1389 p σ) (ec70722_1790_1_1867 p σ m ν t ℓ)

private theorem ec70722_1790_1_1893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_953 ec70722_1790_1_920) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1879 p σ m ν t ℓ (ec70722_1790_1_1484 p sx)

private theorem ec70722_1790_1_1897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_447 (ec70722_1790_1_1374 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_447 (ec70722_1790_1_400 p) (ec70722_1790_1_1374 p σ) (ec70722_1790_1_1886 p σ m ν t ℓ)

private theorem ec70722_1790_1_1900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 50318591999)) ec70722_1790_1_1213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1532 p σ m ν t ℓ ec70722_1790_1_1213 Bool.false (nat_lit 50318591999) (ec70722_1790_1_1893 p σ m ν sx t ℓ)

private theorem ec70722_1790_1_1908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_440 (ec70722_1790_1_1365 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_440 (ec70722_1790_1_491 p) (ec70722_1790_1_1365 p σ) (ec70722_1790_1_1897 p σ m ν t ℓ)

private theorem ec70722_1790_1_1922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_419 (ec70722_1790_1_1352 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_419 (ec70722_1790_1_106 p) (ec70722_1790_1_1352 p σ) (ec70722_1790_1_1908 p σ m ν t ℓ)

private theorem ec70722_1790_1_1935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_397 (ec70722_1790_1_1338 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_397 (ec70722_1790_1_27 σ) (ec70722_1790_1_1338 p σ) (ec70722_1790_1_1922 p σ m ν t ℓ)

private theorem ec70722_1790_1_1950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_364 (ec70722_1790_1_1321 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_364 (ec70722_1790_1_326 p σ) (ec70722_1790_1_1321 p σ) (ec70722_1790_1_1935 p σ m ν t ℓ)

private theorem ec70722_1790_1_1968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_346 (ec70722_1790_1_1296 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_346 (ec70722_1790_1_420 σ) (ec70722_1790_1_1296 p σ) (ec70722_1790_1_1950 p σ m ν t ℓ)

private theorem ec70722_1790_1_1980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_334 (ec70722_1790_1_1239 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_334 (ec70722_1790_1_594 p) (ec70722_1790_1_1239 p σ) (ec70722_1790_1_1968 p σ m ν t ℓ)

private theorem ec70722_1790_1_1994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_282 (ec70722_1790_1_1067 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_282 (ec70722_1790_1_765 p σ) (ec70722_1790_1_1067 p) (ec70722_1790_1_1980 p σ m ν t ℓ)

private theorem ec70722_1790_1_2009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) ec70722_1790_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_673 ec70722_1790_1_255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1523 p σ m ν t ℓ ec70722_1790_1_255 ec70722_1790_1_44 (ec70722_1790_1_1029 p) (ec70722_1790_1_1994 p σ m ν t ℓ)

private theorem ec70722_1790_1_2010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_673 ec70722_1790_1_255) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1520 p σ m ν t ℓ ec70722_1790_1_255 ec70722_1790_1_44 (ec70722_1790_1_1029 p) (ec70722_1790_1_1994 p σ m ν t ℓ)

private theorem ec70722_1790_1_2011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_255 (ec70722_1790_1_1029 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_255 ec70722_1790_1_44 (ec70722_1790_1_1029 p) (ec70722_1790_1_1994 p σ m ν t ℓ)

private theorem ec70722_1790_1_2023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_208 (ec70722_1790_1_993 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_208 ec70722_1790_1_45 (ec70722_1790_1_993 p) (ec70722_1790_1_2011 p σ m ν t ℓ)

private theorem ec70722_1790_1_2024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) ec70722_1790_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_673 ec70722_1790_1_208) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1523 p σ m ν t ℓ ec70722_1790_1_208 ec70722_1790_1_45 (ec70722_1790_1_993 p) (ec70722_1790_1_2011 p σ m ν t ℓ)

private theorem ec70722_1790_1_2040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ) ec70722_1790_1_118 ec70722_1790_1_795 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1519 p σ m ν t ℓ ec70722_1790_1_118 (ec70722_1790_1_522 p) ec70722_1790_1_795 (ec70722_1790_1_2023 p σ m ν t ℓ)

private theorem ec70722_1790_1_2056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17549758354036) ec70722_1790_1_673 (ec70722_1790_1_1500 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_673 ec70722_1790_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1520 p σ m ν t ℓ ec70722_1790_1_62 ec70722_1790_1_527 ec70722_1790_1_515 (ec70722_1790_1_2040 p σ m ν t ℓ)

private theorem ec70722_1790_1_2078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (ec70722_1790_1_115 p) ec70722_1790_1_955 → @LE.le Real Real.instLE ec70722_1790_1_527 (ec70722_1790_1_115 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_711 ec70722_1790_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1533 p σ m ν t ℓ ec70722_1790_1_527 (ec70722_1790_1_115 p) ec70722_1790_1_711 ec70722_1790_1_955 (ec70722_1790_1_2056 p σ m ν t ℓ)

private theorem ec70722_1790_1_2084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_44 ec70722_1790_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1004 ec70722_1790_1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1589 p σ m ν t ℓ (ec70722_1790_1_2009 p σ m ν t ℓ)

private theorem ec70722_1790_1_2085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1004 ec70722_1790_1_758) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2084 p σ m ν t ℓ ec70722_1790_1_145

private theorem ec70722_1790_1_2106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 48640844799)) ec70722_1790_1_1151) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1532 p σ m ν t ℓ ec70722_1790_1_1151 Bool.false (nat_lit 48640844799) (ec70722_1790_1_2085 p σ m ν t ℓ)

private theorem ec70722_1790_1_2161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_91 ec70722_1790_1_44)) (Nat.add ec70722_1790_1_973 ec70722_1790_1_763) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1681 p σ m ν t ℓ (ec70722_1790_1_2010 p σ m ν t ℓ)

private theorem ec70722_1790_1_2170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1521 p σ m ν t ℓ) ec70722_1790_1_45 ec70722_1790_1_745 → @Eq Real ec70722_1790_1_45 ec70722_1790_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1128 ec70722_1790_1_745) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1527 p σ m ν t ℓ ec70722_1790_1_227 ec70722_1790_1_45 ec70722_1790_1_1128 ec70722_1790_1_745 (ec70722_1790_1_2161 p σ m ν t ℓ)

private theorem ec70722_1790_1_2197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE ec70722_1790_1_527 (ec70722_1790_1_115 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_711 ec70722_1790_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2078 p σ m ν t ℓ (ec70722_1790_1_1673 p σ m ν t ℓ)

private theorem ec70722_1790_1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_711 ec70722_1790_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2197 p σ m ν t ℓ (ec70722_1790_1_1483 p)

private theorem ec70722_1790_1_2212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 48640844799)) ec70722_1790_1_1105) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1532 p σ m ν t ℓ ec70722_1790_1_1105 Bool.false (nat_lit 48640844799) (ec70722_1790_1_2204 p σ m ν t ℓ)

private theorem ec70722_1790_1_2225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) ec70722_1790_1_1221 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1115 ec70722_1790_1_1221) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1529 p σ m ν t ℓ ec70722_1790_1_1115 ec70722_1790_1_1221 Bool.false Bool.false (ec70722_1790_1_2212 p σ m ν t ℓ)

private theorem ec70722_1790_1_2348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1115 ec70722_1790_1_1221) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2225 p σ m ν t ℓ (ec70722_1790_1_1900 p σ m ν sx t ℓ)

private theorem ec70722_1790_1_2360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_45 ec70722_1790_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1128 ec70722_1790_1_745) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2170 p σ m ν t ℓ (ec70722_1790_1_2024 p σ m ν t ℓ)

private theorem ec70722_1790_1_2361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1128 ec70722_1790_1_745) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2360 p σ m ν t ℓ ec70722_1790_1_272

private theorem ec70722_1790_1_2364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 48640844799)) ec70722_1790_1_1259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1532 p σ m ν t ℓ ec70722_1790_1_1259 Bool.false (nat_lit 48640844799) (ec70722_1790_1_2361 p σ m ν t ℓ)

private theorem ec70722_1790_1_2368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) ec70722_1790_1_1155 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1266 ec70722_1790_1_1155) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1529 p σ m ν t ℓ ec70722_1790_1_1266 ec70722_1790_1_1155 Bool.false Bool.false (ec70722_1790_1_2364 p σ m ν t ℓ)

private theorem ec70722_1790_1_2434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1266 ec70722_1790_1_1155) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2368 p σ m ν t ℓ (ec70722_1790_1_2106 p σ m ν t ℓ)

private theorem ec70722_1790_1_2435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) ec70722_1790_1_1356 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1373 ec70722_1790_1_1356) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1529 p σ m ν t ℓ ec70722_1790_1_1373 ec70722_1790_1_1356 Bool.false Bool.false (ec70722_1790_1_2434 p σ m ν t ℓ)

private theorem ec70722_1790_1_2463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1373 ec70722_1790_1_1356) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2435 p σ m ν t ℓ (ec70722_1790_1_2348 p σ m ν sx t ℓ)

private theorem ec70722_1790_1_2464_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ∀ (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) ec70722_1790_1_1455 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1521 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1428 ec70722_1790_1_1455) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1529 p σ m ν t ℓ ec70722_1790_1_1428 ec70722_1790_1_1455 Bool.false Bool.true (ec70722_1790_1_2463 p σ m ν sx t ℓ)

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2464_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2464_q842_oai
