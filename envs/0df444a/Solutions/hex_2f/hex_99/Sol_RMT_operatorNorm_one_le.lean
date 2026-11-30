-- Prove2me | solution 1 for RMT.operatorNorm_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:31:35.245259+00:00
-- url     : https://prove2.me/submissions/a1e7832b-fe15-47ea-83b8-fe58899a6c21

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_21.hex_99.Thm_RMT_toEuclideanCLM_one

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} :
    HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  unfold HansonWright.operatorNorm
  rw [toEuclideanCLM_one]
  exact ContinuousLinearMap.norm_id_le
end RMT
