-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.SphericalHecke.fundamentalIntegralConjugate_det_localUnitOrder_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:26:34.206003+00:00
-- url     : https://prove2.me/submissions/82c68a18-5c8e-49b0-940b-6c6aa91b279d

import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Definitions.hex_84.hex_43.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_FiniteGrassmannian
import Definitions.hex_f6.hex_0d.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_LocalLinkReduction
import Theorems.hex_77.hex_b5.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_coe_uniformizerUnit
import Theorems.hex_fc.hex_21.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_diagonalGeneralLinear_apply
import Theorems.hex_fe.hex_69.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_integralGeneralLinear_det_localUnitOrder_eq_zero
import Theorems.hex_c4.hex_59.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_powerSeries_integer_local_triangle
import Theorems.hex_75.hex_2d.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_rankFourSecondCompoundGeneralLinear_inv_val
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.coe_uniformizerUnit
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.diagonalGeneralLinear_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.rankFourSecondCompoundGeneralLinear_inv_val



set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped MatrixGroups
open QEC.Coding.HighDimensionalExpander.FiniteGeometry
namespace QEC.Coding.HighDimensionalExpander.SphericalHecke
theorem _root_.solution
    (k : Type*) [Field k] (d r : ℕ)
    (g : GL (Fin d) (IntegerRing k)) :
    localUnitOrder (Matrix.GeneralLinearGroup.det
      (fundamentalIntegralConjugate k d r g)) = 0 := by
  rw [fundamentalIntegralConjugate]
  simp [map_mul, ← powerSeries_integer_local_triangle,
    integralGeneralLinear_det_localUnitOrder_eq_zero]
end QEC.Coding.HighDimensionalExpander.SphericalHecke
