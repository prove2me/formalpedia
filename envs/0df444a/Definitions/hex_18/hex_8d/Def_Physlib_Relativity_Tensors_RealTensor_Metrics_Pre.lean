-- Prove2me | Definitions.hex_18.hex_8d.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Pre
-- name    : Physlib_Relativity_Tensors_RealTensor_Metrics_Pre
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:20:44.46669+00:00
-- url     : https://prove2.me/theorems/188d9813-3735-525c-b281-07758606694d
-- title:
--   Metric pairings for real Lorentz vectors
-- statement:
--   Preliminary metric and inverse-metric data for the real Lorentz tensor species.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/RealTensor/Metrics/Pre.lean#L1-L191

import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_2d.hex_58.Def_Physlib_Relativity_LorentzGroup_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_73.hex_3b.Def_Physlib_Relativity_Tensors_RealTensor_Matrix_Pre
import Definitions.hex_a8.hex_79.Def_Physlib_Relativity_Tensors_RealTensor_Units_Pre
import Definitions.hex_0d.hex_83.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Basic
import Definitions.hex_9f.hex_89.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
import Definitions.hex_80.hex_2d.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Modules
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Metric for real Lorentz vectors

-/

@[expose] public section

noncomputable section

open Module Matrix MatrixGroups Complex TensorProduct CategoryTheory.MonoidalCategory

namespace Lorentz

open scoped TensorProduct

/-- The metric `ηᵃᵃ` as an element of `(ContrMod d ⊗[ℝ] ContrMod d)`. -/
def ContrMod.metricVal (d : ℕ := 3) : ContrMod d ⊗[ℝ] ContrMod d :=
  contrContrToMatrixRe.symm ((@minkowskiMatrix d))

lemma ContrMod.metricVal_expand_tmul_minkowskiMatrix {d : ℕ} : ContrMod.metricVal d =
    ∑ i, (minkowskiMatrix i i) • (contrBasis d i ⊗ₜ[ℝ] contrBasis d i) := by
  rw [ContrMod.metricVal, contrContrToMatrixRe_symm_expand_tmul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun j _ hj => smul_eq_zero_of_left (minkowskiMatrix.off_diag_zero hj.symm) _

/-- The metric `ηᵃᵃ` as a morphism `𝟙_ (Rep ℝ (LorentzGroup d)) ⟶ ContrMod.rep ⊗ ContrMod.rep`,
  making its invariance under the action of `LorentzGroup d`. -/
def ContrMod.metric (d : ℕ := 3) :
    (Representation.trivial ℝ (LorentzGroup d) ℝ).IntertwiningMap
    ((ContrMod.rep).tprod (ContrMod.rep)) where
  toFun := fun a => a • (ContrMod.metricVal d)
  map_add' := fun x y => add_smul x y _
  map_smul' := fun m x => mul_smul m x _
  isIntertwining' M := by
    refine LinearMap.ext fun x : ℝ => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply]
    change x • (ContrMod.metricVal d) =
      (TensorProduct.map (ContrMod.rep M) (ContrMod.rep M)) (x • (ContrMod.metricVal d))
    simp only [map_smul]
    apply congrArg
    simp only [ContrMod.metricVal]
    conv_rhs =>
      rw [contrContrToMatrixRe_ρ_symm]
    apply congrArg
    simp

lemma ContrMod.metric_apply_one {d : ℕ} : (ContrMod.metric d) (1 : ℝ) = ContrMod.metricVal d :=
  one_smul ℝ _

/-- The metric `ηᵢᵢ` as an element of `(CoMod d ⊗[ℝ] CoMod d)`. -/
def CoMod.metricVal (d : ℕ := 3) : CoMod d ⊗[ℝ] CoMod d :=
  coCoToMatrixRe.symm ((@minkowskiMatrix d))

lemma CoMod.metricVal_expand_tmul_minkowskiMatrix {d : ℕ} : CoMod.metricVal d =
    ∑ i, (minkowskiMatrix i i) • (coBasis d i ⊗ₜ[ℝ] coBasis d i) := by
  rw [CoMod.metricVal, coCoToMatrixRe_symm_expand_tmul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun j _ hj => smul_eq_zero_of_left (minkowskiMatrix.off_diag_zero hj.symm) _

/-- The metric `ηᵢᵢ` as a morphism `𝟙_ (Rep ℂ (LorentzGroup d))) ⟶ CoMod.rep ⊗ CoMod.rep`,
  making its invariance under the action of `LorentzGroup d`. -/
def CoMod.metric (d : ℕ := 3) : (Representation.trivial ℝ (LorentzGroup d) ℝ).IntertwiningMap
    ((CoMod.rep).tprod (CoMod.rep)) where
  toFun := fun a => a • CoMod.metricVal d
  map_add' := fun x y => add_smul x y _
  map_smul' := fun m x => mul_smul m x _
  isIntertwining' M := by
    refine LinearMap.ext fun x : ℝ => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply]
    change x • CoMod.metricVal d =
      (TensorProduct.map (CoMod.rep M) (CoMod.rep M)) (x • CoMod.metricVal d)
    simp only [_root_.map_smul]
    apply congrArg
    simp only [CoMod.metricVal]
    rw [coCoToMatrixRe_ρ_symm]
    apply congrArg
    rw [← LorentzGroup.coe_inv, LorentzGroup.transpose_mul_minkowskiMatrix_mul_self]

lemma CoMod.metric_apply_one {d : ℕ} : (CoMod.metric d) (1 : ℝ) = CoMod.metricVal d :=
  one_smul ℝ _

/-!

## Contraction of metrics

-/

open minkowskiMatrix in
lemma ContrMod.contr_metric {d : ℕ} :
    (TensorProduct.comm ℝ _ _ <|
      (TensorProduct.lid ℝ _).lTensor _ <|
      (ContrMod.contr.toLinearMap.rTensor (CoMod d)).lTensor (ContrMod d) <|
      (TensorProduct.assoc ℝ (ContrMod d) (CoMod d) (CoMod d)).symm.toLinearMap.lTensor
        (ContrMod d) <|
      TensorProduct.assoc ℝ (ContrMod d) (ContrMod d) ((CoMod d) ⊗[ℝ] (CoMod d)) <|
      (ContrMod.metric d 1) ⊗ₜ[ℝ] (CoMod.metric d 1)) = ContrMod.unit d (1 : ℝ) := by
  calc _
    _ = (TensorProduct.comm ℝ _ _ <|
      (TensorProduct.lid ℝ _).lTensor _ <|
      (ContrMod.contr.toLinearMap.rTensor (CoMod d)).lTensor (ContrMod d) <|
      (TensorProduct.assoc ℝ (ContrMod d) (CoMod d) (CoMod d)).symm.toLinearMap.lTensor
        (ContrMod d) <|
      TensorProduct.assoc ℝ (ContrMod d) (ContrMod d) ((CoMod d) ⊗[ℝ] (CoMod d)) <|
      ∑ i, ∑ j, ((η i i * η j j) •
      ((contrBasis d i ⊗ₜ[ℝ] contrBasis d i) ⊗ₜ[ℝ] (coBasis d j ⊗ₜ[ℝ] coBasis d j)))) := by
        congr
        rw [ContrMod.metric_apply_one, CoMod.metric_apply_one,
          ContrMod.metricVal_expand_tmul_minkowskiMatrix,
          CoMod.metricVal_expand_tmul_minkowskiMatrix, sum_tmul]
        simp_rw [tmul_sum, ← smul_tmul', tmul_smul, smul_smul]
    _ = (TensorProduct.comm ℝ _ _ <| (TensorProduct.lid ℝ _).lTensor _ <|
      ∑ i, ∑ j, (minkowskiMatrix i i * minkowskiMatrix j j) •
        (contrBasis d i ⊗ₜ[ℝ] (ContrMod.contr (contrBasis d i ⊗ₜ[ℝ] coBasis d j)
          ⊗ₜ[ℝ] coBasis d j))) := by
        congr
        simp [map_sum, map_smul]
    _ = (TensorProduct.comm ℝ _ _ <| (TensorProduct.lid ℝ _).lTensor _ <|
          ∑ i, contrBasis d i ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℝ] coBasis d i)) := by
        congr
        funext x
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
        · simp [minkowskiMatrix.η_apply_mul_η_apply_diag, ContrMod.contr_basis]
        · intro b _ hb
          simp [ContrMod.contr_basis, if_neg (Ne.symm hb)]
  rw [ContrMod.unit_apply_one, ContrMod.unitVal_expand_tmul]
  simp [map_sum]

open minkowskiMatrix in
lemma CoMod.contr_metric {d : ℕ} :
    (TensorProduct.comm ℝ _ _ <|
    (TensorProduct.lid ℝ _).lTensor _ <|
    (CoMod.contr.toLinearMap.rTensor (ContrMod d)).lTensor (CoMod d) <|
    (TensorProduct.assoc ℝ (CoMod d) (ContrMod d) (ContrMod d)).symm.toLinearMap.lTensor
      (CoMod d) <|
    TensorProduct.assoc ℝ (CoMod d) (CoMod d) ((ContrMod d) ⊗[ℝ] (ContrMod d)) <|
    (CoMod.metric d 1) ⊗ₜ[ℝ] (ContrMod.metric d 1)) = CoMod.unit d (1 : ℝ) := by
  calc _
    _ = (TensorProduct.comm ℝ _ _ <| (TensorProduct.lid ℝ _).lTensor _ <|
      (CoMod.contr.toLinearMap.rTensor (ContrMod d)).lTensor (CoMod d) <|
      (TensorProduct.assoc ℝ (CoMod d) (ContrMod d) (ContrMod d)).symm.toLinearMap.lTensor
        (CoMod d) <|
      TensorProduct.assoc ℝ (CoMod d) (CoMod d) ((ContrMod d) ⊗[ℝ] (ContrMod d)) <|
      ∑ i, ∑ j, ((η i i * η j j) •
      ((coBasis d i ⊗ₜ[ℝ] coBasis d i) ⊗ₜ[ℝ] (contrBasis d j ⊗ₜ[ℝ] contrBasis d j)))) := by
        congr
        rw [CoMod.metric_apply_one, ContrMod.metric_apply_one,
          CoMod.metricVal_expand_tmul_minkowskiMatrix,
          ContrMod.metricVal_expand_tmul_minkowskiMatrix, sum_tmul]
        simp_rw [tmul_sum, ← smul_tmul', tmul_smul, smul_smul]
    _ = (TensorProduct.comm ℝ _ _ <| (TensorProduct.lid ℝ _).lTensor _ <|
      ∑ i, ∑ j, (minkowskiMatrix i i * minkowskiMatrix j j) •
        (coBasis d i ⊗ₜ[ℝ] (CoMod.contr (coBasis d i ⊗ₜ[ℝ] contrBasis d j)
          ⊗ₜ[ℝ] contrBasis d j))) := by
        congr
        simp [map_sum, map_smul]
    _ = (TensorProduct.comm ℝ _ _ <| (TensorProduct.lid ℝ _).lTensor _ <|
          ∑ i, coBasis d i ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℝ] contrBasis d i)) := by
        congr
        funext x
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
        · simp [minkowskiMatrix.η_apply_mul_η_apply_diag, CoMod.contr_basis]
        · intro b _ hb
          simp [CoMod.contr_basis, if_neg (Ne.symm hb)]
  rw [CoMod.unit_apply_one, CoMod.unitVal_expand_tmul]
  simp [map_sum]

end Lorentz

end


