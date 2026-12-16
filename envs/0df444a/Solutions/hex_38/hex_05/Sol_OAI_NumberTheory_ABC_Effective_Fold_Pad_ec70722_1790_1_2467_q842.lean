-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2467_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:49.008309+00:00
-- url     : https://prove2.me/submissions/53529311-e153-4f87-af12-0cecf0e4f9b0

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
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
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

private theorem ec70722_1790_1_703 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec70722_1790_1_512 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_1790_1_466

private theorem ec70722_1790_1_1082 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656

private theorem ec70722_1790_1_1479 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_512 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_1790_1_77 ec70722_1790_1_607 (Nat.add ec70722_1790_1_271 ec70722_1790_1_367) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_512 (nat_lit 0) (ec70722_1790_1_85 ec70722_1790_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_1790_1_659) (ec70722_1790_1_662 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_1790_1_659 ec70722_1790_1_271 ec70722_1790_1_367 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_1790_1_659 ec70722_1790_1_179 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_1790_1_659 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_1790_1_87 (nat_lit 0) ec70722_1790_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_1790_1_659) (ec70722_1790_1_660 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_1790_1_1082) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_1790_1_659 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_1790_1_87) ec70722_1790_1_512 ec70722_1790_1_190 ec70722_1790_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_1790_1_659 ec70722_1790_1_87 ec70722_1790_1_122 (nat_lit 10000000000) (ec70722_1790_1_662 (nat_lit 1) ec70722_1790_1_87 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_1790_1_1082)) (ec70722_1790_1_660 ec70722_1790_1_22 ec70722_1790_1_512 ec70722_1790_1_228 ec70722_1790_1_656) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_1790_1_512 ec70722_1790_1_87 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_1790_1_466)))

private theorem ec70722_1790_1_1483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_1790_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_1790_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec70722_1790_1_512 (ec70722_1790_1_68 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_1790_1_1479

private theorem ec70722_1790_1_1501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_675 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)

private theorem ec70722_1790_1_1502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_675 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)

private theorem ec70722_1790_1_1504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)

private theorem ec70722_1790_1_1505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129832144) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129832144) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129832144) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)

private theorem ec70722_1790_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1790_1_1503 p σ m ν t ℓ)

private theorem ec70722_1790_1_1508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_1790_1_1503 p σ m ν t ℓ)

private theorem ec70722_1790_1_1510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1790_1_1503 p σ m ν t ℓ)

private theorem ec70722_1790_1_1512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_1790_1_1503 p σ m ν t ℓ)

private theorem ec70722_1790_1_1514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1790_1_1503 p σ m ν t ℓ)

private theorem ec70722_1790_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1790_1_1503 p σ m ν t ℓ)

private theorem ec70722_1790_1_1582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_669 (ec70722_1790_1_1494 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_669 ec70722_1790_1_48 (ec70722_1790_1_1494 p σ m ν t ℓ) (ec70722_1790_1_1504 p σ m ν t ℓ)

private theorem ec70722_1790_1_1587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_664 (ec70722_1790_1_1490 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_664 ec70722_1790_1_41 (ec70722_1790_1_1490 p σ m ν t ℓ) (ec70722_1790_1_1582 p σ m ν t ℓ)

private theorem ec70722_1790_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_658 (ec70722_1790_1_1486 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_658 (ec70722_1790_1_98 m) (ec70722_1790_1_1486 p σ m ν t ℓ) (ec70722_1790_1_1587 p σ m ν t ℓ)

private theorem ec70722_1790_1_1635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_635 (ec70722_1790_1_1478 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_635 ec70722_1790_1_39 (ec70722_1790_1_1478 p σ m ν t ℓ) (ec70722_1790_1_1615 p σ m ν t ℓ)

private theorem ec70722_1790_1_1647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_614 (ec70722_1790_1_1475 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_614 ec70722_1790_1_40 (ec70722_1790_1_1475 p σ m ν t ℓ) (ec70722_1790_1_1635 p σ m ν t ℓ)

private theorem ec70722_1790_1_1648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_675 ec70722_1790_1_614) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1501 p σ m ν t ℓ ec70722_1790_1_614 ec70722_1790_1_40 (ec70722_1790_1_1475 p σ m ν t ℓ) (ec70722_1790_1_1635 p σ m ν t ℓ)

private theorem ec70722_1790_1_1661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1790_1_40)) (Nat.mul (nat_lit 10) ec70722_1790_1_963) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1514 p σ m ν t ℓ ec70722_1790_1_40 ec70722_1790_1_963 (nat_lit 10) (ec70722_1790_1_1648 p σ m ν t ℓ)

private theorem ec70722_1790_1_1671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) (ec70722_1790_1_115 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_675 ec70722_1790_1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1502 p σ m ν t ℓ ec70722_1790_1_608 (ec70722_1790_1_115 p) (ec70722_1790_1_1471 p σ m ν t ℓ) (ec70722_1790_1_1647 p σ m ν t ℓ)

private theorem ec70722_1790_1_1672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_608 (ec70722_1790_1_1471 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_608 (ec70722_1790_1_115 p) (ec70722_1790_1_1471 p σ m ν t ℓ) (ec70722_1790_1_1647 p σ m ν t ℓ)

private theorem ec70722_1790_1_1677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_44) ec70722_1790_1_764 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_91 ec70722_1790_1_44)) (Nat.add ec70722_1790_1_965 ec70722_1790_1_764) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1515 p σ m ν t ℓ ec70722_1790_1_91 ec70722_1790_1_44 ec70722_1790_1_965 ec70722_1790_1_764 (ec70722_1790_1_1661 p σ m ν t ℓ)

private theorem ec70722_1790_1_1697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_600 (ec70722_1790_1_1465 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_600 (ec70722_1790_1_100 ν) (ec70722_1790_1_1465 p σ m ν t ℓ) (ec70722_1790_1_1672 p σ m ν t ℓ)

private theorem ec70722_1790_1_1715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_593 (ec70722_1790_1_1461 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_593 (ec70722_1790_1_489 m) (ec70722_1790_1_1461 p σ m ν t ℓ) (ec70722_1790_1_1697 p σ m ν t ℓ)

private theorem ec70722_1790_1_1732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_580 (ec70722_1790_1_1457 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_580 (ec70722_1790_1_46 p) (ec70722_1790_1_1457 p σ m ν t ℓ) (ec70722_1790_1_1715 p σ m ν t ℓ)

private theorem ec70722_1790_1_1752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_575 (ec70722_1790_1_1454 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_575 (ec70722_1790_1_398 p) (ec70722_1790_1_1454 p σ m ν t ℓ) (ec70722_1790_1_1732 p σ m ν t ℓ)

private theorem ec70722_1790_1_1769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_560 (ec70722_1790_1_1448 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_560 ec70722_1790_1_47 (ec70722_1790_1_1448 p σ m ν t ℓ) (ec70722_1790_1_1752 p σ m ν t ℓ)

private theorem ec70722_1790_1_1788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_542 (ec70722_1790_1_1443 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_542 (ec70722_1790_1_425 p) (ec70722_1790_1_1443 p σ m ν t ℓ) (ec70722_1790_1_1769 p σ m ν t ℓ)

private theorem ec70722_1790_1_1801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_531 (ec70722_1790_1_1434 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_531 (ec70722_1790_1_380 σ) (ec70722_1790_1_1434 p σ m ν t ℓ) (ec70722_1790_1_1788 p σ m ν t ℓ)

private theorem ec70722_1790_1_1815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_517 (ec70722_1790_1_1430 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_517 (ec70722_1790_1_392 p) (ec70722_1790_1_1430 p σ m ν t ℓ) (ec70722_1790_1_1801 p σ m ν t ℓ)

private theorem ec70722_1790_1_1831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_504 (ec70722_1790_1_1425 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_504 (ec70722_1790_1_427 p) (ec70722_1790_1_1425 p σ m ν t ℓ) (ec70722_1790_1_1815 p σ m ν t ℓ)

private theorem ec70722_1790_1_1846 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_495 (ec70722_1790_1_1416 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_495 (ec70722_1790_1_692 p m t ℓ) (ec70722_1790_1_1416 p σ m ν t ℓ) (ec70722_1790_1_1831 p σ m ν t ℓ)

private theorem ec70722_1790_1_1857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_481 (ec70722_1790_1_1414 p σ m ν t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_481 (ec70722_1790_1_555 m ν) (ec70722_1790_1_1414 p σ m ν t ℓ) (ec70722_1790_1_1846 p σ m ν t ℓ)

private theorem ec70722_1790_1_1876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_468 (ec70722_1790_1_1390 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_468 (ec70722_1790_1_938 p m ν t ℓ) (ec70722_1790_1_1390 p σ) (ec70722_1790_1_1857 p σ m ν t ℓ)

private theorem ec70722_1790_1_1891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_445 (ec70722_1790_1_1375 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_445 (ec70722_1790_1_400 p) (ec70722_1790_1_1375 p σ) (ec70722_1790_1_1876 p σ m ν t ℓ)

private theorem ec70722_1790_1_1902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_428 (ec70722_1790_1_1366 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_428 (ec70722_1790_1_491 p) (ec70722_1790_1_1366 p σ) (ec70722_1790_1_1891 p σ m ν t ℓ)

private theorem ec70722_1790_1_1914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_412 (ec70722_1790_1_1351 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_412 (ec70722_1790_1_106 p) (ec70722_1790_1_1351 p σ) (ec70722_1790_1_1902 p σ m ν t ℓ)

private theorem ec70722_1790_1_1926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_396 (ec70722_1790_1_1337 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_396 (ec70722_1790_1_27 σ) (ec70722_1790_1_1337 p σ) (ec70722_1790_1_1914 p σ m ν t ℓ)

private theorem ec70722_1790_1_1941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_365 (ec70722_1790_1_1323 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_365 (ec70722_1790_1_326 p σ) (ec70722_1790_1_1323 p σ) (ec70722_1790_1_1926 p σ m ν t ℓ)

private theorem ec70722_1790_1_1957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_348 (ec70722_1790_1_1297 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_348 (ec70722_1790_1_420 σ) (ec70722_1790_1_1297 p σ) (ec70722_1790_1_1941 p σ m ν t ℓ)

private theorem ec70722_1790_1_1972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_333 (ec70722_1790_1_1242 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_333 (ec70722_1790_1_594 p) (ec70722_1790_1_1242 p σ) (ec70722_1790_1_1957 p σ m ν t ℓ)

private theorem ec70722_1790_1_1986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_291 (ec70722_1790_1_1069 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_291 (ec70722_1790_1_765 p σ) (ec70722_1790_1_1069 p) (ec70722_1790_1_1972 p σ m ν t ℓ)

private theorem ec70722_1790_1_1996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) ec70722_1790_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_675 ec70722_1790_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1502 p σ m ν t ℓ ec70722_1790_1_215 ec70722_1790_1_44 (ec70722_1790_1_1031 p) (ec70722_1790_1_1986 p σ m ν t ℓ)

private theorem ec70722_1790_1_1997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_215 (ec70722_1790_1_1031 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_215 ec70722_1790_1_44 (ec70722_1790_1_1031 p) (ec70722_1790_1_1986 p σ m ν t ℓ)

private theorem ec70722_1790_1_1998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_675 ec70722_1790_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1501 p σ m ν t ℓ ec70722_1790_1_215 ec70722_1790_1_44 (ec70722_1790_1_1031 p) (ec70722_1790_1_1986 p σ m ν t ℓ)

private theorem ec70722_1790_1_2012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_675 ec70722_1790_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1501 p σ m ν t ℓ ec70722_1790_1_164 ec70722_1790_1_45 (ec70722_1790_1_995 p) (ec70722_1790_1_1997 p σ m ν t ℓ)

private theorem ec70722_1790_1_2013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) ec70722_1790_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_675 ec70722_1790_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1502 p σ m ν t ℓ ec70722_1790_1_164 ec70722_1790_1_45 (ec70722_1790_1_995 p) (ec70722_1790_1_1997 p σ m ν t ℓ)

private theorem ec70722_1790_1_2014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_164 (ec70722_1790_1_995 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_164 ec70722_1790_1_45 (ec70722_1790_1_995 p) (ec70722_1790_1_1997 p σ m ν t ℓ)

private theorem ec70722_1790_1_2028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ) ec70722_1790_1_128 ec70722_1790_1_794 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1505 p σ m ν t ℓ ec70722_1790_1_128 (ec70722_1790_1_522 p) ec70722_1790_1_794 (ec70722_1790_1_2014 p σ m ν t ℓ)

private theorem ec70722_1790_1_2029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) ec70722_1790_1_527 ec70722_1790_1_708 → @Eq Real ec70722_1790_1_527 ec70722_1790_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_746 ec70722_1790_1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1507 p σ m ν t ℓ ec70722_1790_1_45 ec70722_1790_1_527 ec70722_1790_1_746 ec70722_1790_1_708 (ec70722_1790_1_2012 p σ m ν t ℓ)

private theorem ec70722_1790_1_2037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1790_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1790_1_675 ec70722_1790_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1501 p σ m ν t ℓ ec70722_1790_1_54 ec70722_1790_1_527 ec70722_1790_1_520 (ec70722_1790_1_2028 p σ m ν t ℓ)

private theorem ec70722_1790_1_2038 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129832144) ec70722_1790_1_675 (ec70722_1790_1_1498 p σ m ν t ℓ)) ec70722_1790_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1790_1_675 ec70722_1790_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1502 p σ m ν t ℓ ec70722_1790_1_54 ec70722_1790_1_527 ec70722_1790_1_520 (ec70722_1790_1_2028 p σ m ν t ℓ)

private theorem ec70722_1790_1_2058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (ec70722_1790_1_115 p) ec70722_1790_1_950 → @LE.le Real Real.instLE ec70722_1790_1_527 (ec70722_1790_1_115 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_715 ec70722_1790_1_950) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1510 p σ m ν t ℓ ec70722_1790_1_527 (ec70722_1790_1_115 p) ec70722_1790_1_715 ec70722_1790_1_950 (ec70722_1790_1_2037 p σ m ν t ℓ)

private theorem ec70722_1790_1_2065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_44 ec70722_1790_1_99 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1008 ec70722_1790_1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1507 p σ m ν t ℓ ec70722_1790_1_99 ec70722_1790_1_44 ec70722_1790_1_1008 ec70722_1790_1_761 (ec70722_1790_1_1514 p σ m ν t ℓ ec70722_1790_1_48 ec70722_1790_1_996 (nat_lit 10) (ec70722_1790_1_1501 p σ m ν t ℓ ec70722_1790_1_669 ec70722_1790_1_48 (ec70722_1790_1_1494 p σ m ν t ℓ) (ec70722_1790_1_1504 p σ m ν t ℓ))) (ec70722_1790_1_1996 p σ m ν t ℓ)

private theorem ec70722_1790_1_2066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1008 ec70722_1790_1_761) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2065 p σ m ν t ℓ ec70722_1790_1_145

private theorem ec70722_1790_1_2083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 358399)) ec70722_1790_1_1148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1512 p σ m ν t ℓ ec70722_1790_1_1148 Bool.false (nat_lit 358399) (ec70722_1790_1_2066 p σ m ν t ℓ)

private theorem ec70722_1790_1_2107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) ec70722_1790_1_1114 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1157 ec70722_1790_1_1114) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1508 p σ m ν t ℓ ec70722_1790_1_1157 ec70722_1790_1_1114 Bool.false Bool.false (ec70722_1790_1_2083 p σ m ν t ℓ)

private theorem ec70722_1790_1_2151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1790_1_91 ec70722_1790_1_44)) (Nat.add ec70722_1790_1_965 ec70722_1790_1_764) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1677 p σ m ν t ℓ (ec70722_1790_1_1998 p σ m ν t ℓ)

private theorem ec70722_1790_1_2158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1790_1_1503 p σ m ν t ℓ) ec70722_1790_1_45 ec70722_1790_1_740 → @Eq Real ec70722_1790_1_45 ec70722_1790_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1127 ec70722_1790_1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1507 p σ m ν t ℓ ec70722_1790_1_227 ec70722_1790_1_45 ec70722_1790_1_1127 ec70722_1790_1_740 (ec70722_1790_1_2151 p σ m ν t ℓ)

private theorem ec70722_1790_1_2182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE ec70722_1790_1_527 (ec70722_1790_1_115 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_715 ec70722_1790_1_950) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2058 p σ m ν t ℓ (ec70722_1790_1_1671 p σ m ν t ℓ)

private theorem ec70722_1790_1_2189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_715 ec70722_1790_1_950) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2182 p σ m ν t ℓ (ec70722_1790_1_1483 p)

private theorem ec70722_1790_1_2200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 358399)) ec70722_1790_1_1106) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1512 p σ m ν t ℓ ec70722_1790_1_1106 Bool.false (nat_lit 358399) (ec70722_1790_1_2189 p σ m ν t ℓ)

private theorem ec70722_1790_1_2331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_527 ec70722_1790_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_746 ec70722_1790_1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2029 p σ m ν t ℓ (ec70722_1790_1_2038 p σ m ν t ℓ)

private theorem ec70722_1790_1_2332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_746 ec70722_1790_1_708) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2331 p σ m ν t ℓ ec70722_1790_1_703

private theorem ec70722_1790_1_2336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 358399)) ec70722_1790_1_1041) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1512 p σ m ν t ℓ ec70722_1790_1_1041 Bool.false (nat_lit 358399) (ec70722_1790_1_2332 p σ m ν t ℓ)

private theorem ec70722_1790_1_2341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) ec70722_1790_1_1267 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1054 ec70722_1790_1_1267) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1508 p σ m ν t ℓ ec70722_1790_1_1054 ec70722_1790_1_1267 Bool.false Bool.false (ec70722_1790_1_2336 p σ m ν t ℓ)

private theorem ec70722_1790_1_2352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real ec70722_1790_1_45 ec70722_1790_1_227 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1127 ec70722_1790_1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2158 p σ m ν t ℓ (ec70722_1790_1_2013 p σ m ν t ℓ)

private theorem ec70722_1790_1_2353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1127 ec70722_1790_1_740) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2352 p σ m ν t ℓ ec70722_1790_1_272

private theorem ec70722_1790_1_2357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.mul (Nat.succ (nat_lit 358399)) ec70722_1790_1_1261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1512 p σ m ν t ℓ ec70722_1790_1_1261 Bool.false (nat_lit 358399) (ec70722_1790_1_2353 p σ m ν t ℓ)

private theorem ec70722_1790_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1157 ec70722_1790_1_1114) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2107 p σ m ν t ℓ (ec70722_1790_1_2200 p σ m ν t ℓ)

private theorem ec70722_1790_1_2447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1054 ec70722_1790_1_1267) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2341 p σ m ν t ℓ (ec70722_1790_1_2357 p σ m ν t ℓ)

private theorem ec70722_1790_1_2448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) ec70722_1790_1_1344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1355 ec70722_1790_1_1344) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1508 p σ m ν t ℓ ec70722_1790_1_1355 ec70722_1790_1_1344 Bool.false Bool.false (ec70722_1790_1_2447 p σ m ν t ℓ)

private theorem ec70722_1790_1_2466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1355 ec70722_1790_1_1344) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_2448 p σ m ν t ℓ (ec70722_1790_1_2378 p σ m ν t ℓ)

private theorem ec70722_1790_1_2467_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) ec70722_1790_1_1451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1790_1_1503 p σ m ν t ℓ) (Nat.add ec70722_1790_1_1421 ec70722_1790_1_1451) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m ν : Nat) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_1790_1_1508 p σ m ν t ℓ ec70722_1790_1_1421 ec70722_1790_1_1451 Bool.false Bool.false (ec70722_1790_1_2466 p σ m ν t ℓ)

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2467_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_1790_1_2467_q842_oai
