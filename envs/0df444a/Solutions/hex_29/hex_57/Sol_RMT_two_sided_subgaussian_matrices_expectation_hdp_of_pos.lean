-- Prove2me | solution 1 for RMT.two_sided_subgaussian_matrices_expectation_hdp_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:01.860576+00:00
-- url     : https://prove2.me/submissions/f3a876a1-0ede-4034-bb83-266d6c573621

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_88.hex_d3.Thm_RMT_sampleCovarianceDeviationOperatorNorm_expectation_hdp_bound_of_pos

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    two_sided_subgaussian_matrices_expectation_hdp A μ := by
  intro hA
  refine ⟨152 * hdpHansonWrightConstant, ?_, ?_⟩
  · exact mul_pos (by norm_num) hdpHansonWrightConstant_pos
  · intro K hK_def hK
    exact sampleCovarianceDeviationOperatorNorm_expectation_hdp_bound_of_pos
      (m := m) (n := n) hm hn (A := A) (μ := μ) hA hK_def hK
end RMT
