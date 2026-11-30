-- Prove2me | Definitions.hex_e2.hex_ca.Def_Physlib_Relativity_Fermions_Dirac_GammaMatrices
-- name    : Physlib_Relativity_Fermions_Dirac_GammaMatrices
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:41:08.602115+00:00
-- url     : https://prove2.me/theorems/e2ca9f2b-3d67-522e-8f22-cdf4f0fa0ec7
-- title:
--   Gamma endomorphisms of Dirac spinors
-- statement:
--   The gamma endomorphisms in the chiral basis and the matrix-coordinate constructions used to express their Clifford relations.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Fermions/Dirac/GammaMatrices.lean#L1-L315

import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_eb.hex_5f.Def_Physlib_Relativity_Fermions_Dirac_Basic
import Definitions.hex_8a.hex_17.Def_Physlib_Relativity_Fermions_Weyl_DualRightHanded
import Definitions.hex_8a.hex_1b.Def_Physlib_Relativity_Fermions_Weyl_LeftHanded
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
import Definitions.hex_51.hex_4e.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Basic
import Definitions.hex_18.hex_8d.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Pre
import Definitions.hex_a8.hex_79.Def_Physlib_Relativity_Tensors_RealTensor_Units_Pre
import Definitions.hex_24.hex_d4.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Basic
import Definitions.hex_80.hex_ff.Def_Physlib_Relativity_Tensors_RealTensor_Vector_MinkowskiProduct
import Definitions.hex_0d.hex_83.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Basic
import Definitions.hex_9f.hex_89.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
import Definitions.hex_80.hex_2d.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Modules
import Definitions.hex_f2.hex_8e.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Tensorial
import Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Definitions.hex_ea.hex_66.Def_Physlib_Relativity_Tensors_TensorSpecies_DualBasis
import Definitions.hex_b5.hex_2f.Def_Physlib_Relativity_Tensors_Tensorial
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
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
import Mathlib.RepresentationTheory.Irreducible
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
Copyright (c) 2026 Zhuoran Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuoran Li
-/

/-!
# Gamma endomorphisms of Dirac fermions

The basis `chiralBasis` orders the coordinates as
`(left 0, left 1, dualRight 0, dualRight 1)`. The Weyl bases are the standard
coordinate bases: the first component has an undotted upper spinor index and the
second a dotted lower spinor index.

`gammaMatrix` is Clifford multiplication by a real Lorentz vector, valued in
complex linear endomorphisms of `Dirac`. Physlib's `Lorentz.Vector` has upper
Lorentz indices and uses the Pauli basis `(1, -σ¹, -σ², -σ³)` for its Hermitian
matrix representation. Thus `gammaMatrix v` has upper-right block
`v⁰ 1 - vⁱ σⁱ` and lower-left block `v⁰ 1 + vⁱ σⁱ` in the chiral basis.

The upper-index components `gamma μ` are derived by raising the index of
`gammaMatrix (Lorentz.Vector.basis μ)`. In particular,
`gammaMatrix v = v⁰ gamma 0 - vⁱ gamma i`, with signature `(+,-,-,-)`.
These coordinates differ from the Dirac representation in
`Physlib.Relativity.CliffordAlgebra`.

The Clifford relations hold at the endomorphism level. The chirality operator
`gamma5` has matrix `diag(-1, -1, 1, 1)`, and defines the complementary projectors
`leftChiralProjector` and `rightChiralProjector`.
-/

@[expose] public section

namespace Fermion.Dirac

noncomputable section

open Complex Matrix

open scoped Lorentz.Vector

/-! ## A. Clifford multiplication by Lorentz vectors -/

/-- Clifford multiplication by a Lorentz vector on `Dirac`, defined using its chiral basis.
This map is real linear because `Lorentz.Vector` is a real vector space. Each value is
a complex linear endomorphism; multiplication is composition, with the right factor first. -/
def gammaMatrix : Lorentz.Vector →ₗ[ℝ] Module.End ℂ Dirac :=
  (Matrix.toLinAlgEquiv chiralBasis).toLinearEquiv.toLinearMap.restrictScalars ℝ ∘ₗ
    { toFun v :=
        (fromBlocks 0 (∑ μ, (minkowskiMatrix μ μ * v μ) • PauliMatrix.pauliMatrix μ)
          (∑ μ, v μ • PauliMatrix.pauliMatrix μ) 0).submatrix
          (finSumFinEquiv (m := 2) (n := 2)).symm
          (finSumFinEquiv (m := 2) (n := 2)).symm
      map_add' v w := by
        ext i j
        obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
        obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
        simp only [Matrix.add_apply, submatrix_apply, Equiv.symm_apply_apply]
        cases i <;> cases j <;>
          simp [fromBlocks, Lorentz.Vector.apply_add, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' r v := by
        simp only [Lorentz.Vector.apply_smul, RingHom.id_apply, mul_left_comm _ r,
          ← smul_smul, ← Finset.smul_sum]
        ext i j
        obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
        obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
        simp only [Matrix.smul_apply, submatrix_apply, Equiv.symm_apply_apply]
        cases i <;> cases j <;> simp [fromBlocks] }

/-! ## B. Upper-index gamma components -/

/-- The upper-index gamma components `γ^μ`, obtained by raising the index of
Clifford multiplication on the Lorentz basis. Their chiral blocks are `[0, σ^μ; bar σ^μ, 0]`. -/
def gamma (μ : Fin 1 ⊕ Fin 3) : Module.End ℂ Dirac :=
  minkowskiMatrix μ μ • gammaMatrix (Lorentz.Vector.basis μ)

end

end Fermion.Dirac


