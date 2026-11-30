-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_segre_ne_zero_291e8e330c27
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:48.124621+00:00
-- url     : https://prove2.me/submissions/4ef40315-4a0c-4155-9bb1-f06e5e975902

import Mathlib
import Definitions.hex_24.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightPtsIntegralPoints
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints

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
open ReciprocityTheory.ChartRestriction.G MeasureTheory
open GroundTheory.Heights₂.Heights.PtsIntegralPoints
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PtsIntegralPoints
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) : Geo.segre z ≠ 0 := by
  choose i hi using hz
  intro h
  have := congrFun h i
  simp only [Geo.segre, Pi.zero_apply] at this
  exact Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hi k) this
end GroundTheory.Heights₂.Heights.PtsIntegralPoints
