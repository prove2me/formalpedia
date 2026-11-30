-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_firstLin_1e3e60a1e9e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:48:59.259805+00:00
-- url     : https://prove2.me/submissions/278803a0-b74a-47a9-90b6-d57dc33de783

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
import Theorems.hex_b8.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_linPointMap_firstLin_666b492bcc97

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeBase
theorem _root_.solution (α : T → k) (M : T → Fin 1 → k) (a b : k) (n : T → ℤ) :
    chartEval α M a b (firstLin n) = (∑ t, n t • α t) * a⁻¹ := by
  simp [chartEval, linPointMap_firstLin, chartPt]
end GroundTheory.Heights₂.Heights.LinearPrimeBase
