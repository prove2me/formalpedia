-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HtInteriorNotUniversal_proof_c2c9f3bcc146
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:21.415503+00:00
-- url     : https://prove2.me/submissions/4564cd96-9ff0-4a58-939f-707f09285b7c

import Mathlib
import Definitions.hex_32.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_b7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegree
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_d2.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
import Theorems.hex_f1.hex_26.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isArithVar_ptIdeal_108e077d33d5
import Theorems.hex_8f.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomogIdeal_ptIdeal_e81d9b0dd54b
import Theorems.hex_f2.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_degC_ptIdeal_pos_b97d82bc76d5
import Theorems.hex_ca.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_heightMU_scaled_3db603a6e5fc
import Theorems.hex_ca.hex_91.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_N_06b279af22d3
import Theorems.hex_8c.hex_73.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_f_cff4a3c31232
import Theorems.hex_03.hex_69.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_j__2b44f2337fa8
import Theorems.hex_32.hex_28.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mCoordIdeal_yLine_1445442fc678
import Theorems.hex_0b.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo Line
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace HtInteriorNotUniversal
theorem _root_.solution (hMu : MuMetricLine.Statement) : HtInteriorNotUniversal.Statement := by
  intro II hII R Ch rd Lval
  set h1 := fsHeight_nonneg II hII
  set X := heightMU (lineDataScaled II h1 1 one_pos) (lineHodgeScaled II h1 1 one_pos) R 1 1 ptIdeal
  set β := -Ch * abelian₂ 16 rd Lval
  refine ⟨Real.exp (2 * (β - X - 1)), Real.exp_pos _, fun c hc hcle hN ↦ ?_⟩
  have hPX : (lineDataScaled II h1 c hc).PX ≤ ptIdeal := by
    show mCoordIdeal yLine ≤ _
    rw [mCoordIdeal_yLine]
    exact bot_le
  have h := hN 16 (by rw [lineDataScaled_f, lineDataScaled_N]; norm_num) 1 1 one_pos le_rfl one_pos le_rfl
    ptIdeal isArithVar_ptIdeal hPX (fun z _ hz ↦ Set.notMem_empty z hz)
  rw [heightMU_scaled hMu II hII R 1 1 isArithVar_ptIdeal isMultiHomogIdeal_ptIdeal degC_ptIdeal_pos c hc,
    Real.log_sqrt hc.le] at h
  have hK : (lineDataScaled II h1 c hc).KA = 0 := rfl
  rw [lineDataScaled_f, lineDataScaled_j', hK] at h
  have hlog : Real.log c ≤ 2 * (β - X - 1) := by
    rw [← Real.log_exp (2 * (β - X - 1))]
    exact Real.log_le_log hc hcle
  push_cast at h
  linarith
end HtInteriorNotUniversal
end GroundTheory.Heights₂.Heights.LowerBoundFree
