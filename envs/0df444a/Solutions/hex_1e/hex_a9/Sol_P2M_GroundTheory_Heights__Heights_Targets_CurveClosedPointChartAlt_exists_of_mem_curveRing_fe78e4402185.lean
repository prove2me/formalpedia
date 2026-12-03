-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_exists_of_mem_curveRing_fe78e4402185
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:18:45.461185+00:00
-- url     : https://prove2.me/submissions/c0b89baf-ff41-4733-aeda-9bb174f16ce9

import Mathlib
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
import Definitions.hex_3c.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointChart
import Definitions.hex_14.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PClosedPointUnitSection
import Definitions.hex_81.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveClosedPointChart
import Theorems.hex_39.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveClosedPointChartAlt_map_chartRingZ_cf637a2ed69f
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveClosedPointChartAlt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω] (y : (Σ k, ι k) → Ω) (f : ∀ k, ι k)
variable {y f}
namespace GroundTheory.Heights₂.Heights.Targets.CurveClosedPointChartAlt
theorem _root_.solution (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) {b : Ω} (hb : b ∈ curveRing y) :
    ∃ x : fld y f, (x : Ω) = b := by
  have h := mem_curveRing.mp hb f hf
  rw [← map_chartRingZ hf f hf, Subalgebra.mem_map] at h
  obtain ⟨x, -, hx⟩ := h
  exact ⟨x, hx⟩
end GroundTheory.Heights₂.Heights.Targets.CurveClosedPointChartAlt
