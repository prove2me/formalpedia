-- Prove2me | solution 1 for RMT.avg_row_column_norm_le_matrixOperatorNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:07.845167+00:00
-- url     : https://prove2.me/submissions/4e481c9c-f4f6-4602-a4f7-adda4d9a223b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_4f.hex_d3.Thm_RMT_norm_matrixColumnVector_le_matrixOperatorNorm
import Theorems.hex_e8.hex_9e.Thm_RMT_norm_matrixRowVector_le_matrixOperatorNorm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (‖matrixRowVector A i‖ + ‖matrixColumnVector A j‖) / 2 ≤ matrixOperatorNorm A := by
  have hrow := norm_matrixRowVector_le_matrixOperatorNorm A i
  have hcol := norm_matrixColumnVector_le_matrixOperatorNorm A j
  nlinarith
end RMT
