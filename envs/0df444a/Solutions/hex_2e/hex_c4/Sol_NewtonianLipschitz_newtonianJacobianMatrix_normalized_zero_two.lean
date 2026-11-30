-- Prove2me | solution 1 for NewtonianLipschitz.newtonianJacobianMatrix_normalized_zero_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:32:15.287912+00:00
-- url     : https://prove2.me/submissions/538230b2-acf9-42bd-abef-2b662ca21ee4

module
public import Definitions.hex_77.hex_39.Def_NewtonianLipschitz_Derivative
public import Definitions.hex_bc.hex_a1.Def_NewtonianLipschitz_JacobianRows
public import Definitions.hex_e7.hex_e8.Def_NewtonianLipschitz_JacobianMatrix
public import Theorems.hex_a2.hex_2d.Thm_NewtonianLipschitz_newtonianJacobianMatrix_entry
public import Theorems.hex_cc.hex_48.Thm_NewtonianLipschitz_normalizedVector_zero
public import Theorems.hex_db.hex_93.Thm_NewtonianLipschitz_normalizedVector_one
public import Theorems.hex_d1.hex_0f.Thm_NewtonianLipschitz_normalizedVector_two
public import Theorems.hex_2a.hex_04.Thm_NewtonianLipschitz_ofLp_toPhysicalVec3
public import Theorems.hex_a2.hex_de.Thm_NewtonianLipschitz_toPhysicalVec3_apply
public import Theorems.hex_66.hex_95.Thm_NewtonianLipschitz_toPhysicalVec3_zero
attribute [local simp] NewtonianLipschitz.ofLp_toPhysicalVec3
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_apply
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_zero


attribute [local simp] NewtonianLipschitz.normalizedVector_zero
attribute [local simp] NewtonianLipschitz.normalizedVector_one
attribute [local simp] NewtonianLipschitz.normalizedVector_two

set_option autoImplicit true
@[expose] public section
public section
open Matrix WithLp
open scoped NNReal Topology InnerProductSpace
open NewtonianLipschitz
namespace NewtonianLipschitz
theorem _root_.solution
    (μ u v : ℝ) :
    newtonianJacobianMatrix μ (normalizedVector u v) 0 2 =
      (μ / euclideanRadius (normalizedVector u v) ^ 5) *
        (3 * v) := by
  rw [newtonianJacobianMatrix_entry]
  norm_num [Fin.ext_iff, normalizedVector_zero, normalizedVector_one, normalizedVector_two]
end NewtonianLipschitz
