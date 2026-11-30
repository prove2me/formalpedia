-- Prove2me | solution 1 for RMT.matrix_toEuclideanCLM_isSymmetric_of_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:43.724954+00:00
-- url     : https://prove2.me/submissions/772e978e-3278-4379-a83f-f65fc51b8688

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_bc.hex_e2.Thm_RMT_matrix_toEuclideanLin_isSymmetric_of_isSymm
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (A.toEuclideanLin.toContinuousLinearMap).IsSymmetric := by
  have hlin := matrix_toEuclideanLin_isSymmetric_of_isSymm hA
  exact LinearMap.IsSymmetric.isSelfAdjoint
    (A := A.toEuclideanLin.toContinuousLinearMap) (by simpa using hlin) |>.isSymmetric
end RMT
