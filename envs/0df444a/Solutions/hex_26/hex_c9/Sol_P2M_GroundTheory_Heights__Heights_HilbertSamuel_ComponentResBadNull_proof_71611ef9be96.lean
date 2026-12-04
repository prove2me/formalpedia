-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBadNull_proof_71611ef9be96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:08.973469+00:00
-- url     : https://prove2.me/submissions/58e87e1b-815e-40dc-95d2-d8cadb8899a6

import Mathlib
import Definitions.hex_6d.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResBadNull
import Definitions.hex_70.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ComponentResBadNullFlat
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_37.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResBadNull
import Theorems.hex_6f.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResBridge_ram_null_a1285a56dcf2
import Theorems.hex_1f.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResBridge_psi0_null_1945cbc1adc8
import Theorems.hex_34.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResBridge_D_null_d796392db77f
import Theorems.hex_8b.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResBridge_analyticAt_resProj_de06806215a2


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ComponentResBadNull
theorem _root_.solution : ComponentResBadNull.Statement := by
  intro K _ _ ι _ P e W R Ψ hP hW hΨ j
  refine measure_mono_null ?_ (measure_union_null (measure_union_null (ResBridge.D_null R j)
    (ResBridge.psi0_null R hP hW Ψ hΨ j)) (ResBridge.ram_null R hP hW Ψ hΨ j))
  rintro u ⟨hu, hbad⟩
  rcases hbad with (hD | h0) | ⟨k, hk, hnot⟩
  · exact Or.inl (Or.inl ⟨hu, hD⟩)
  · exact Or.inl (Or.inr ⟨hu, h0⟩)
  · by_cases h0 : Ψ (segre (R.pt ((R.atlas.chart j).symm u))) 0 = 0
    · exact Or.inl (Or.inr ⟨hu, h0⟩)
    · refine Or.inr ⟨hu, h0, k, hk, ?_⟩
      by_contra hdet
      exact hnot ⟨ResBridge.analyticAt_resProj R Ψ _ k hk h0, hdet⟩
end ComponentResBadNull
end GroundTheory.Heights₂.Heights.HilbertSamuel
