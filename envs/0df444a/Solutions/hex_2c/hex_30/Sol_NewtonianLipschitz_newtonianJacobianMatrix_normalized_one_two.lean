-- Prove2me | solution 1 for NewtonianLipschitz.newtonianJacobianMatrix_normalized_one_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:32:57.533173+00:00
-- url     : https://prove2.me/submissions/82dd0729-607a-419f-85f0-606815458b49

module
public import Definitions.hex_e7.hex_e8.Def_NewtonianLipschitz_JacobianMatrix
public import Definitions.hex_37.hex_ab.Def_NewtonianLipschitz_ScalarMaximum
public import Definitions.hex_f0.hex_b3.Def_NewtonianLipschitz_NormalizedSharpBound
public import Theorems.hex_a2.hex_2d.Thm_NewtonianLipschitz_newtonianJacobianMatrix_entry
public import Theorems.hex_db.hex_93.Thm_NewtonianLipschitz_normalizedVector_one
public import Theorems.hex_d1.hex_0f.Thm_NewtonianLipschitz_normalizedVector_two
public import Theorems.hex_cc.hex_48.Thm_NewtonianLipschitz_normalizedVector_zero
attribute [local simp] NewtonianLipschitz.normalizedVector_one
attribute [local simp] NewtonianLipschitz.normalizedVector_two
attribute [local simp] NewtonianLipschitz.normalizedVector_zero



set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
namespace NewtonianLipschitz
theorem _root_.solution
    (μ u v : ℝ) :
    newtonianJacobianMatrix μ (normalizedVector u v) 1 2 =
      (μ / euclideanRadius (normalizedVector u v) ^ 5) *
        (3 * u * v) := by
  rw [newtonianJacobianMatrix_entry]
  norm_num [Fin.ext_iff, normalizedVector_zero, normalizedVector_one, normalizedVector_two] <;> ring
end NewtonianLipschitz
