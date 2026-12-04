-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.stOrbCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:54.470642+00:00
-- url     : https://prove2.me/submissions/39955c3f-1a46-4f70-ba23-afe6abe038dc

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_68.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOrbIntOfIsCompactCentConj
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariant
import Definitions.hex_82.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StOrbCpt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_82.Thm_GlobalTheory_Orb_isProperOrbit_realUJ
import Theorems.hex_19.hex_a3.Thm_GlobalTheory_haar_UJ_isMulRightInvariant
import Theorems.hex_a9.hex_46.Thm_GlobalTheory_hasOrbInt_of_isCompact_cent_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1
namespace GlobalTheory.PsCo.Pc1
theorem _root_.solution : GlobalTheory.PsCo.Pc1.StOrbCpt := by
  intro n ε μ _ s hs hT dt _ _ y f hf hc
  haveI : μ.IsMulRightInvariant := GlobalTheory.haar_UJ_isMulRightInvariant n ε μ
  exact GlobalTheory.hasOrbInt_of_isCompact_cent_conj _ μ s hT dt (isProperOrbit_realUJ hs) y f hf hc
end GlobalTheory.PsCo.Pc1
