-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_RowPoisson_rowPoisson_half_implies_one_0f0face1ac32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:50:39.991073+00:00
-- url     : https://prove2.me/submissions/93664916-2fea-4e02-a079-da9e7ca1d22f

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_f5.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_ExistsIntOfIsIntegralThree
import Definitions.hex_e0.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_FourierTailEqEisRest
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
import Definitions.hex_7d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_RowPoissonHalfImpliesOne
import Theorems.hex_40.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_freqIntegral_eq_c4e43c7a2716
import Theorems.hex_aa.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LeavesOrthogonalSum_rowSum_eq_cbc43c8b59e6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum
namespace RowPoisson
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson.Statement →
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum.RowPoisson.Statement := by
  intro h τ s hs m hm
  have h' := h τ m hm s (by linarith)
  simpa [rowSum_eq, freqIntegral_eq, GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.expTwoPiI,
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum.expTwoPiI] using h'
end RowPoisson
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LeavesOrthogonalSum
