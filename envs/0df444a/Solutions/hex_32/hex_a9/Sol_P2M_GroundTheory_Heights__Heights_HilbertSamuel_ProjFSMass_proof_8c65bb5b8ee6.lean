-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFSMass_proof_8c65bb5b8ee6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:15:29.879486+00:00
-- url     : https://prove2.me/submissions/b8a5889a-69e5-4500-a364-4df7039870fb

import Mathlib
import Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
import Definitions.hex_28.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFSMass
import Theorems.hex_19.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_isGoodProj
import Theorems.hex_e9.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_ptsIntegralAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ProjFSMass
theorem _root_.solution : ProjFSMass.Statement := by
  intro D Ω _ _ κ _ x e m hfr hFS
  exact ⟨gbPsi e, gb_isGoodProj hfr, gb_ptsIntegralAt hfr hFS⟩
end ProjFSMass
end GroundTheory.Heights₂.Heights.HilbertSamuel
