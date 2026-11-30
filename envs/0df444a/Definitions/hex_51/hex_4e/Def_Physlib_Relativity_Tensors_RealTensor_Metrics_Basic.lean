-- Prove2me | Definitions.hex_51.hex_4e.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Basic
-- name    : Physlib_Relativity_Tensors_RealTensor_Metrics_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:38:39.989734+00:00
-- url     : https://prove2.me/theorems/514e7348-1e38-54b3-9796-683a2875b307
-- title:
--   Metrics as real Lorentz tensors
-- statement:
--   The Minkowski metric and its dual represented as real Lorentz tensors, with the corresponding component data.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/RealTensor/Metrics/Basic.lean#L1-L191

import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_2d.hex_58.Def_Physlib_Relativity_LorentzGroup_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_cc.hex_8a.Def_Physlib_Relativity_Tensors_ComponentIdx_Contraction
import Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
import Definitions.hex_f1.hex_82.Def_Physlib_Relativity_Tensors_ComponentIdx_Single
import Definitions.hex_b4.hex_c7.Def_Physlib_Relativity_Tensors_Constructors
import Definitions.hex_9c.hex_21.Def_Physlib_Relativity_Tensors_Contraction_Basic
import Definitions.hex_2f.hex_e6.Def_Physlib_Relativity_Tensors_Contraction_Basis
import Definitions.hex_26.hex_42.Def_Physlib_Relativity_Tensors_Contraction_Pure
import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Definitions.hex_a0.hex_70.Def_Physlib_Relativity_Tensors_MetricTensor
import Definitions.hex_47.hex_88.Def_Physlib_Relativity_Tensors_Product
import Definitions.hex_d6.hex_96.Def_Physlib_Relativity_Tensors_RealTensor_Basic
import Definitions.hex_73.hex_3b.Def_Physlib_Relativity_Tensors_RealTensor_Matrix_Pre
import Definitions.hex_18.hex_8d.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Pre
import Definitions.hex_a8.hex_79.Def_Physlib_Relativity_Tensors_RealTensor_Units_Pre
import Definitions.hex_0d.hex_83.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Basic
import Definitions.hex_9f.hex_89.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
import Definitions.hex_80.hex_2d.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Modules
import Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Definitions.hex_ea.hex_66.Def_Physlib_Relativity_Tensors_TensorSpecies_DualBasis
import Definitions.hex_b5.hex_2f.Def_Physlib_Relativity_Tensors_Tensorial
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Sneiderman, Joseph Tooby-Smith
-/

/-!

## Metrics as real Lorentz tensors

-/

@[expose] public section

open Module

open Matrix

open MatrixGroups

open TensorProduct

noncomputable section

namespace realLorentzTensor

/-!

## Definitions.

-/

/-- The metric `ηᵢᵢ` as a real Lorentz tensor. -/
abbrev coMetric (d : ℕ := 3) : (realLorentzTensor d).Tensor ![.down, .down] :=
  (realLorentzTensor d).metricTensor .down

/-- The metric `ηⁱⁱ` as a real Lorentz tensor. -/
abbrev contrMetric (d : ℕ := 3) : (realLorentzTensor d).Tensor ![.up, .up] :=
  (realLorentzTensor d).metricTensor .up

/-!

## Notation

-/

/-- The metric `ηᵢᵢ` as a real Lorentz tensors. -/
scoped[realLorentzTensor] notation "η'" => @coMetric

/-- The metric `ηⁱⁱ` as a real Lorentz tensors. -/
scoped[realLorentzTensor] notation "η" => @contrMetric

/-!

## Equivalent forms of the metrics

-/

open TensorSpecies

open Tensor

lemma coMetric_repr_apply_eq_minkowskiMatrix {d : ℕ}
    (b : ComponentIdx (S := realLorentzTensor d) ![Color.down, Color.down]) :
    (Tensor.basis _).repr (coMetric d) b =
    minkowskiMatrix (b 0) (b 1) := by
  change (Tensor.basis _).repr
    (metricTensor (S := realLorentzTensor d) Color.down) b = _
  rw [metricTensor_basis_repr,
    show ((realLorentzTensor d).metric Color.down) (1 : ℝ) = Lorentz.CoMod.metricVal d from
      Lorentz.CoMod.metric_apply_one,
    Lorentz.CoMod.metricVal_expand_tmul_minkowskiMatrix]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, Basis.tensorProduct_repr_tmul_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (b 0)] <;>
    simp +contextual [minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]

end realLorentzTensor


