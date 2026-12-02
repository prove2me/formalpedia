-- Prove2me | solution 1 for LateralTheory.EWeil.AbsorbPf.Absorb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:42:26.873165+00:00
-- url     : https://prove2.me/submissions/3ef15cef-90a6-45f3-a657-34525f4a0c5c

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Theorems.hex_6d.hex_ad.Thm_LateralTheory_EWeil_AbsorbPf_Sys2_of
import Theorems.hex_b5.hex_92.Thm_LateralTheory_E_AbsorbPf_etaleAbsorbing_of_strongFilteredEtaleSystemExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf
namespace LateralTheory.EWeil.AbsorbPf
theorem _root_.solution (hM : Model) (hP : Pair) (hC : Coeq) : LateralTheory.E.ColimPf.Absorb :=
  LateralTheory.E.AbsorbPf.etaleAbsorbing_of_strongFilteredEtaleSystemExists (Sys2_of hM hP hC)
end LateralTheory.EWeil.AbsorbPf
