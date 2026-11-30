-- Prove2me | solution 1 for GlobalTheory.SignedHC.InCoset.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:16.776132+00:00
-- url     : https://prove2.me/submissions/f19b60f0-9ce0-4857-b668-8c6153f714f0

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_1c.hex_87.Thm_GlobalTheory_SignedHC_inCoset_block
import Theorems.hex_72.hex_ab.Thm_GlobalTheory_SignedHC_entries_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
namespace InCoset
theorem _root_.solution {c : ℚ} {t : ℕ} {S : SPar} (h : InCoset (c + ((t : ℚ) + 1) / 2) (entries S)) (o : Orientation) :
    InCoset (c + ((t : ℚ) + 1) / 2) (entries (lift o c t S)) := by
  intro x hx
  rw [entries_lift, mem_union] at hx
  exact hx.elim (h x) (inCoset_block c t x)
end InCoset
end GlobalTheory.SignedHC
