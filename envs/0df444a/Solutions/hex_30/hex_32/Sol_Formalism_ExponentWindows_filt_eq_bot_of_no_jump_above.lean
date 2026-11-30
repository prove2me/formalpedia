-- Prove2me | solution 1 for Formalism.ExponentWindows.filt_eq_bot_of_no_jump_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:12:52.169891+00:00
-- url     : https://prove2.me/submissions/8edf8525-8b1b-408b-90e1-412bb5ba6301

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Theorems.hex_a4.hex_39.Thm_Formalism_ExponentWindows_filt_eq_of_no_jump

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {K D : Type} [Field K] [AddCommGroup D] [Module K D]
namespace Formalism.ExponentWindows
theorem _root_.solution (Fil : ℤ → Submodule K D) (hA : Antitone Fil) (hi : ℤ) (hhi : Fil hi = ⊥) (a : ℤ)
    (h : ∀ u, a ≤ u → Fil u = Fil (u+1)) : ∀ u, a ≤ u → Fil u = ⊥ := by
  intro u hu
  rcases le_or_gt hi u with hul | hul
  · exact le_bot_iff.mp (by rw [← hhi]; exact hA hul)
  · rw [filt_eq_of_no_jump Fil u hi hul.le (fun v h1 _ => h v (by omega)), hhi]
end Formalism.ExponentWindows
