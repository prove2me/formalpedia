-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWEqvL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:47.376132+00:00
-- url     : https://prove2.me/submissions/0963a87f-69a5-42d3-9235-e1e5294ffe55

import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Theorems.hex_4a.hex_4a.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_iso
import Theorems.hex_28.hex_8f.Thm_P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_comp_caa21b9a73fa2d31
import Theorems.hex_11.hex_ea.Thm_P2M_RH_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_section_3c7913193e8dbc26

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution (hGm : LeafWGm) (hT : LeafWTors) : LeafWEqvL := by
  intro hH q _ d R _ I hI hq g hg i
  obtain ⟨e, he⟩ := hT d R I hI
  obtain ⟨hsm, hsu⟩ := hGm d R I
  have hA2 : Eqv _ (cechAug (gmU d R I)) (tw q i) := hH.2.1 _ (gmU d R I) (tw q i)
  exact eqv_of_section _ g _ _ (he g hg) (eqv_comp _ _ _ _ (eqv_of_iso _ e _) hA2)
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
