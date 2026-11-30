-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__relevant_iff_d969656bb823
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:12:17.271009+00:00
-- url     : https://prove2.me/submissions/d614389f-289d-4eb6-becb-5171b2eeb28a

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
theorem _root_.solution (V : Ideal (MRing ι)) : IsRelevant (V.map (ren e)) ↔ IsRelevant V := by
  refine forall_congr' fun k => ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := (e k).surjective i
    exact ⟨j, by rwa [← ren_X, mem_map_ringEquiv_iff] at hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨e k j, by rwa [← ren_X, mem_map_ringEquiv_iff]⟩
end CoverDenseAlt.Rename₂
