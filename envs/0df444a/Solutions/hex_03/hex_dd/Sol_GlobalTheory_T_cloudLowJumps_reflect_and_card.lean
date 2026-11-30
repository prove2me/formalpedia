-- Prove2me | solution 1 for GlobalTheory.T.cloudLowJumps_reflect_and_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:11.582055+00:00
-- url     : https://prove2.me/submissions/2731070b-28c1-414a-ad8b-a322e905555e

import Mathlib
import Definitions.hex_ad.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CloudLowJumpsReflectAndCard
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CloudLowJumpsReflectAndCardStatement
import Theorems.hex_f3.hex_06.Thm_GlobalTheory_HTW_jR_symm_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Ranks} (P : HCParam R) (j : Fin R.m), jR P j false = (jR P j true).map (fun u => (R.t : ℤ) - 1 - u) ∧ ∀ s, (jW P j s).card = R.r ∧ (jR P j s).card = R.nV ∧ (jT2 P j s).card = R.r ∧ jT2 P j s ≤ jT1 P j s := by
  first | exact @GlobalTheory.HTW.jR_symm_card | exact GlobalTheory.HTW.jR_symm_card | (intros; apply GlobalTheory.HTW.jR_symm_card <;> assumption)
end _root_.GlobalTheory.T
