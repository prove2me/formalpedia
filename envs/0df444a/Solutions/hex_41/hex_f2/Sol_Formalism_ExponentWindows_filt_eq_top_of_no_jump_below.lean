-- Prove2me | solution 1 for Formalism.ExponentWindows.filt_eq_top_of_no_jump_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:09:59.403499+00:00
-- url     : https://prove2.me/submissions/2b9f1e0b-04fc-4718-b48b-a8c7a9b8749f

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
theorem _root_.solution (Fil : ℤ → Submodule K D) (hA : Antitone Fil) (lo : ℤ) (hlo : Fil lo = ⊤) (a : ℤ)
    (h : ∀ u, u < a → Fil u = Fil (u+1)) : ∀ u, u ≤ a → Fil u = ⊤ := by
  intro u hu
  rcases le_or_gt u lo with hul | hul
  · exact top_unique (by rw [← hlo]; exact hA hul)
  · rw [← filt_eq_of_no_jump Fil lo u hul.le (fun v _ h2 => h v (by omega)), hlo]
end Formalism.ExponentWindows
