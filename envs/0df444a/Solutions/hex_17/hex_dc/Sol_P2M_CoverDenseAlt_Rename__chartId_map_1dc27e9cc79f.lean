-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__chartId_map_1dc27e9cc79f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:39.926702+00:00
-- url     : https://prove2.me/submissions/8304eb80-6b5c-4e31-8ba3-0f0cc093606c

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Theorems.hex_da.hex_43.Thm_P2M_CoverDenseAlt_Rename__ren_X_b6a11d2d2ef1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
namespace CoverDenseAlt.Rename₂
theorem _root_.solution (V : Ideal (MRing ι)) (c : ∀ k, ι k) :
    (chartId V c).map (ren e) = chartId (V.map (ren e)) fun k => e k (c k) := by
  unfold chartId
  rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp]
  congr 3
  funext k
  simp [ren_X]
end CoverDenseAlt.Rename₂
