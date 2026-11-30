-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.SphericalHecke.fundamentalCoweight_rankThree_two_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:19:15.670476+00:00
-- url     : https://prove2.me/submissions/bd77d25e-fb38-468c-b1b2-81154c12aef0

import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Theorems.hex_75.hex_2d.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_rankFourSecondCompoundGeneralLinear_inv_val
import Theorems.hex_88.hex_a6.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_scalar_mul_fundamentalDiagonal_rankThree_two_inv
import Theorems.hex_77.hex_b5.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_coe_uniformizerUnit
import Theorems.hex_fc.hex_21.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_diagonalGeneralLinear_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.coe_uniformizerUnit
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.diagonalGeneralLinear_apply


attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.rankFourSecondCompoundGeneralLinear_inv_val

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped LocalTopology MatrixGroups Pointwise Valued
open Module
universe u
namespace QEC.Coding.HighDimensionalExpander.SphericalHecke
theorem _root_.solution
    (k : Type u) [Field k] :
    (fundamentalCoweight k 3 2)⁻¹ =
      permutationCoweight k Fin.revPerm *
        fundamentalCoweight k 3 1 *
        (permutationCoweight k Fin.revPerm)⁻¹ := by
  have h := congrArg Matrix.ProjGenLinGroup.mk
    (scalar_mul_fundamentalDiagonal_rankThree_two_inv k)
  simpa only [map_mul, map_inv, Matrix.ProjGenLinGroup.mk_scalar, one_mul,
    fundamentalCoweight, permutationCoweight] using h
end QEC.Coding.HighDimensionalExpander.SphericalHecke
