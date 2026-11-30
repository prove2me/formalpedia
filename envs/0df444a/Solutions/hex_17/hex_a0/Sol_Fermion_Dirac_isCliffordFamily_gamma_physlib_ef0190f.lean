-- Prove2me | solution 1 for Fermion.Dirac.isCliffordFamily_gamma_physlib_ef0190f
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:54:16.412778+00:00
-- url     : https://prove2.me/submissions/c83895e5-7c26-413e-b726-3bb2a1ff8aaf

import Definitions.hex_e1.hex_7c.Def_PhyslibAlpha_Relativity_Fermions_Dirac_MinimalDimension
import Definitions.hex_39.hex_d5.Def_PhyslibAlpha_Relativity_PauliMatrices_Anticommuting
import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_eb.hex_5f.Def_Physlib_Relativity_Fermions_Dirac_Basic
import Definitions.hex_e2.hex_ca.Def_Physlib_Relativity_Fermions_Dirac_GammaMatrices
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
import Theorems.hex_70.hex_c4.Thm_Fermion_Dirac_gammaMatrix_anticomm

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/

section

/-!

# Lorentz Vectors

In this module we define Lorentz vectors as real Lorentz tensors with a single up index.
We create an API around Lorentz vectors to make working with them as easy as possible.

-/

@[expose] public section

open Module

open Matrix

open MatrixGroups

open Complex

open TensorProduct

noncomputable section

namespace Lorentz

namespace Vector

open InnerProductSpace

/-!

## Basis

-/

@[simp]
private lemma basis_apply {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) :
    basis μ ν = if μ = ν then 1 else 0 := by
  simp [basis]
  rw [Pi.basisFun_apply, Pi.single_apply]
  congr 1
  exact Lean.Grind.eq_congr' rfl rfl

end Vector

end Lorentz
end
end
end

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/

section

/-!

# Minkowski product on Lorentz vectors

In this module we define and create an API around the Minkowski product on Lorentz vectors.

-/

@[expose] public section

open Module

open Matrix

open MatrixGroups

noncomputable section

namespace Lorentz

open realLorentzTensor

namespace Vector

open TensorSpecies

open Tensor

/-!

# The minkowskiProduct

-/

private lemma minkowskiProduct_apply {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = minkowskiProductMap p q := rfl

private lemma minkowskiProduct_symm {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = ⟪q, p⟫ₘ := by
  rw [minkowskiProduct_apply, minkowskiProductMap_symm]
  rfl

private lemma minkowskiProduct_toCoord {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = p (Sum.inl 0) * q (Sum.inl 0) - ∑ i, p (Sum.inr i) * q (Sum.inr i) := by
  rw [minkowskiProduct_apply, minkowskiProductMap_toCoord]

private lemma minkowskiProduct_toCoord_minkowskiMatrix {d : ℕ} (p q : Vector d) :
    ⟪p, q⟫ₘ = ∑ μ, minkowskiMatrix μ μ * p μ * q μ := by
  rw [minkowskiProduct_toCoord]
  simp only [Fin.isValue, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, minkowskiMatrix.inl_0_inl_0, one_mul, minkowskiMatrix.inr_i_inr_i,
    neg_mul, Finset.sum_neg_distrib]
  rfl

@[simp]
private lemma minkowskiProduct_basis_left {d : ℕ} (μ : Fin 1 ⊕ Fin d) (p : Vector d) :
    ⟪basis μ, p⟫ₘ = minkowskiMatrix μ μ * p μ := by
  rw [minkowskiProduct_toCoord_minkowskiMatrix]
  simp

@[simp]
private lemma minkowskiProduct_basis_right {d : ℕ} (μ : Fin 1 ⊕ Fin d) (p : Vector d) :
    ⟪p, basis μ⟫ₘ = minkowskiMatrix μ μ * p μ := by
  rw [minkowskiProduct_symm, minkowskiProduct_basis_left]

end Vector

end Lorentz
end
end
end

/-
Copyright (c) 2026 Zhuoran Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuoran Li
-/

section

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

/-! ## B. Upper-index gamma components -/

/-- The Clifford anticommutator for gamma endomorphisms, with signature `(+,-,-,-)`. -/
private theorem gamma_anticomm (μ ν : Fin 1 ⊕ Fin 3) :
    gamma μ * gamma ν + gamma ν * gamma μ =
      (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Module.End ℂ Dirac) := by
  simp only [gamma, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (minkowskiMatrix ν ν), ← smul_add, gammaMatrix_anticomm]
  rw [smul_smul, ← Complex.coe_smul]
  fin_cases μ <;> fin_cases ν <;>
    norm_num [minkowskiMatrix.off_diag_zero, Sum.inl_ne_inr, Sum.inr_ne_inl]

end

end Fermion.Dirac
end
end


/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/

/-!

# The gamma matrices need four dimensions

## i. Overview

A Clifford family is a choice of `n × n` complex matrices `γ^μ`, one for each Lorentz index,
with `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} 1`. Dirac (1928) found one with `n = 4`, and no smaller
size works. Each `γ^μ` squares to `± 1`, so it is invertible, and `γ^0 γ^1 = -γ^1 γ^0` forces
`det (γ^0 γ^1) = (-1)ⁿ det (γ^0 γ^1)`: the size is even. Size two is excluded by the three
Pauli matrices: `γ^0, i γ^1, i γ^2, i γ^3` would be four anticommuting `2 × 2` involutions, and
`2 × 2` holds at most three. The Dirac endomorphisms `gamma` of Physlib, written as `4 × 4`
matrices, attain the bound.

## ii. Key results

- `IsCliffordFamily` : the relation `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} 1`.
- `IsCliffordFamily.even` : a Clifford family has even size.
- `IsCliffordFamily.ne_two` : there are no `2 × 2` Clifford families.
- `IsCliffordFamily.four_le` : a nonempty Clifford family has size at least four.
- `isCliffordFamily_gamma` : the Dirac gamma matrices are a Clifford family.
- `isLeast_size_isCliffordFamily` : the smallest size of a Clifford family is four.

## iii. Table of contents

- A. Clifford families
- B. The size is even
- C. Size two is excluded
- D. Dirac's matrices attain the bound

## iv. References

* P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. London A 117 (1928)
  610–624.

-/

open Fermion

open Fermion.Dirac

open Matrix Complex

/-!

## A. Clifford families

-/

/-!

## D. Dirac's matrices attain the bound

-/

theorem solution : IsCliffordFamily fun μ => endEquivMatrix (gamma μ) := fun μ ν => by
  rw [← map_mul, ← map_mul, ← map_add, gamma_anticomm, map_smul, map_one]
