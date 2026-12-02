-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.tp_mem_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:37:15.183193+00:00
-- url     : https://prove2.me/submissions/5f8ea675-9ad5-46c8-a199-ad137279a08e

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_a9.hex_d9.Thm_Formalism_ExponentWindows_G_PT_xi_mono
import Theorems.hex_7c.hex_88.Thm_Formalism_ExponentWindows_G_PT_tw_shift
import Theorems.hex_88.hex_7c.Thm_Formalism_ExponentWindows_G_xi_shift_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution (a m : ℤ) (f : Amb LL Ks D) :
    tp Ks a • f ∈ Xi Ks (Tw (LL := LL) (D := D) m) ↔ f ∈ Xi Ks (Tw (LL := LL) (D := D) (m - a)) := by
  rw [xi_shift_holds LL Ks D]
  constructor
  · exact xi_mono fun i => le_of_eq (tw_shift m a i)
  · exact xi_mono fun i => le_of_eq (tw_shift m a i).symm
end Formalism.ExponentWindows.G.PT
