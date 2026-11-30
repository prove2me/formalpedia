-- Prove2me | solution 1 for GlobalTheory.SignedHC.inCoset_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:16:34.521603+00:00
-- url     : https://prove2.me/submissions/a0c8ebb1-4155-4dcc-a318-06fe200a8490

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block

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
theorem _root_.solution (c : ℚ) (t : ℕ) : InCoset (c + ((t : ℚ) + 1) / 2) (TPar.block c t) := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := mem_block.1 hx
  exact ⟨-1 - a, by push_cast; ring⟩
end GlobalTheory.SignedHC
