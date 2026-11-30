-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.lt_parM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:22:22.559792+00:00
-- url     : https://prove2.me/submissions/c2ec2e9b-b9fa-44c7-969c-9c760046bc39

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution (ℓ hh g : ℕ) (hℓ : 2 ≤ ℓ) : hh + 2 * g < (ℓ - 1) * parM ℓ hh g := by
  unfold parM
  have hm : 0 < ℓ - 1 := by omega
  first
    | exact Nat.lt_mul_div_succ _ hm
    | (have h1 := Nat.div_add_mod (hh + 2 * g) (ℓ - 1)
       have h2 := Nat.mod_lt (hh + 2 * g) hm
       nlinarith)
end Formalism.ExponentWindows.E.Prim
