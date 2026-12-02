-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ULog.final_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:20.80632+00:00
-- url     : https://prove2.me/submissions/6a4bd409-7e5c-4848-a778-24de19865033

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ULog
theorem _root_.solution {c t K S V : ℝ} (hc : 0 < c) (ht : 0 < t) (hS : 1 ≤ S) (hK1 : c⁻¹ ≤ K)
    (hK2 : t ≤ K * S) (hV : min c t⁻¹ ≤ V) : 1 ≤ K * S * V := by
  have hK0 : 0 < K := lt_of_lt_of_le (inv_pos.2 hc) hK1
  have hKS : 0 < K * S := mul_pos hK0 (by linarith)
  have h1 : (K * S)⁻¹ ≤ min c t⁻¹ := by
    refine le_min ?_ ?_
    · rw [inv_le_comm₀ hKS hc]
      exact hK1.trans (le_mul_of_one_le_right hK0.le hS)
    · exact inv_anti₀ ht hK2
  have h2 : (K * S)⁻¹ ≤ V := h1.trans hV
  calc (1 : ℝ) = K * S * (K * S)⁻¹ := (mul_inv_cancel₀ hKS.ne').symm
    _ ≤ K * S * V := mul_le_mul_of_nonneg_left h2 hKS.le
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog
