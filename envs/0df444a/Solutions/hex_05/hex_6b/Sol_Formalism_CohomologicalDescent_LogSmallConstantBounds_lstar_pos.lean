-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LogSmallConstantBounds.lstar_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T23:15:59.832631+00:00
-- url     : https://prove2.me/submissions/bfc49b91-b73c-4fb4-8e26-6ecb8125c064

import Definitions.hex_97.hex_1c.Def_Formalism_PieriBlockIdeals_MertensReciprocalElementary
import Definitions.hex_d4.hex_49.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SharperSizeNeedsMleKFalse
import Definitions.hex_69.hex_7a.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LocalComponentGL
import Definitions.hex_e6.hex_5d.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LogarithmEquivalence
import Definitions.hex_23.hex_36.Def_Formalism_RankGapBounds_RankGapProofs_CardLargePrimeFactorsLeOneHolds
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Theorems.hex_ad.hex_70.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_lstar_eq_div
import Theorems.hex_46.hex_5d.Thm_P2M_Formalism_CohomologicalDescent_LogSmallConstantBounds_b_pos__c78f2de8288c
import Theorems.hex_cf.hex_dc.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_natBounds
import Theorems.hex_bd.hex_e9.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_lstarDenom_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds
open Classical
namespace Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem _root_.solution {P : Par} (H : P.Hyp) (G : P.Large) : 0 < P.lstar := by
  have nb := natBounds H
  rw [lstar_eq_div]
  exact div_pos (mul_pos (by linarith [nb.m1]) (b_pos' P)) (lstarDenom_pos H G)
end Formalism.CohomologicalDescent.LogSmallConstantBounds
