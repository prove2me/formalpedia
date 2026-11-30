-- Prove2me | solution 1 for Formalism.L2.Th1.F.ThreeTermRelation.threeTermNum_eq_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T10:26:17.745488+00:00
-- url     : https://prove2.me/submissions/4a6d8238-e457-499b-892a-c2e73d7d668d

import Definitions.hex_0c.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaLine
import Definitions.hex_07.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_ThreeTermNumEqTwistedGammaOfSigmaZero
import Theorems.hex_a2.hex_ff.Thm_Formalism_L2_Th1_F_ThreeTermRelation_wp_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.ThreeTermRelation
variable (L : PeriodPair) (b c : ℂ)
namespace Formalism.L2.Th1.F.ThreeTermRelation
theorem _root_.solution {z : ℂ} (h : z + -b ∈ L.lattice) : nAux L b c z = 0 := by
  obtain ⟨h1, h2⟩ := wp_congr L h
  unfold nAux threeTermDet
  rw [h1, h2]; ring
end Formalism.L2.Th1.F.ThreeTermRelation
