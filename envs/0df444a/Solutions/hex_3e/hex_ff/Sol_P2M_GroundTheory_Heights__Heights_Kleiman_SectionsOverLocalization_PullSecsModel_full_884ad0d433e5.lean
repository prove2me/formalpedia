-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_full_884ad0d433e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:45:20.384202+00:00
-- url     : https://prove2.me/submissions/85371284-9f8c-4408-a1d7-bf84995e56b8

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
import Theorems.hex_9c.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_secOver_of_mem_pullSecs_d7297ca82cba
import Theorems.hex_ee.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_pullSecs_of_mem_secOver_1fcd696a54fc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace PullSecsModel
theorem _root_.solution : PullSecsModel.Statement := by
  intro S _ K₁ _ ι₁ _ K₀ _ _ ι₀ _ Ω _ _ y₁ y₀ k₀ N N' e x x' hx hS _ hy _ hsame Q β hQ
  subst hx
  ext t
  exact ⟨PullSecsModel.mem_secOver_of_mem_pullSecs hy hsame β Q hQ t,
    PullSecsModel.mem_pullSecs_of_mem_secOver hy hsame β Q hQ t⟩
end PullSecsModel
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
