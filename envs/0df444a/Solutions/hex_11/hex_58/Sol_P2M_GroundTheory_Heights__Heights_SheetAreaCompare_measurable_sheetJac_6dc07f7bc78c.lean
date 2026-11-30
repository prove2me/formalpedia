-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SheetAreaCompare_measurable_sheetJac_6dc07f7bc78c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:29.235057+00:00
-- url     : https://prove2.me/submissions/ab943799-63ab-4f21-87ff-80389176853c

import Mathlib
import Definitions.hex_61.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetAreaCompare
import Definitions.hex_ea.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetImageArea
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_b9.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PProjectionFormula
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Theorems.hex_f6.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_continuous_areaJacobian_b8921d31322f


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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.SheetAreaCompare
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.SheetAreaCompare
theorem _root_.solution (s : (Fin d → ℂ) → Fin n → ℂ) : Measurable (sheetJac s) := by
  let φ : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).toContinuousLinearMap
  let ψ : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm.toContinuousLinearMap
  have h : sheetJac s = (fun M : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin n) =>
      areaJacobian (M : EuclideanSpace ℂ (Fin d) →ₗ[ℝ] EuclideanSpace ℂ (Fin n))) ∘
        (fun L : (Fin d → ℂ) →L[ℝ] (Fin n → ℂ) => ψ.comp (L.comp φ)) ∘ fderiv ℝ s := by
    funext y
    rfl
  rw [h]
  have hc : Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin n → ℂ) => ψ.comp (L.comp φ) := by fun_prop
  exact continuous_areaJacobian.measurable.comp (hc.measurable.comp (measurable_fderiv ℝ s))
end GroundTheory.Heights₂.Heights.SheetAreaCompare
