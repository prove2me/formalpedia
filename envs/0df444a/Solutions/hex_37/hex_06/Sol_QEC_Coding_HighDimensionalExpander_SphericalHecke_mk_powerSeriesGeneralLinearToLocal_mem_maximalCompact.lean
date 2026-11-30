-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.SphericalHecke.mk_powerSeriesGeneralLinearToLocal_mem_maximalCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T10:44:13.608691+00:00
-- url     : https://prove2.me/submissions/8a56d483-d4a1-4580-9514-a21c4f0b2692

import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Theorems.hex_c4.hex_59.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_powerSeries_integer_local_triangle

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped LocalTopology MatrixGroups Pointwise Valued
open Module
universe u
namespace QEC.Coding.HighDimensionalExpander.SphericalHecke
theorem _root_.solution
    {k : Type u} [Field k] {d : ℕ}
    (g : GL (Fin d) (IntegerRing k)) :
    Matrix.ProjGenLinGroup.mk (powerSeriesGeneralLinearToLocal k d g) ∈
      maximalCompact k d := by
  rw [mem_maximalCompact_iff]
  refine ⟨powerSeriesGeneralLinearToInteger k d g, ?_⟩
  change Matrix.ProjGenLinGroup.mk
      (integralGeneralLinearToLocal k d
        (powerSeriesGeneralLinearToInteger k d g)) = _
  rw [powerSeries_integer_local_triangle]
end QEC.Coding.HighDimensionalExpander.SphericalHecke
