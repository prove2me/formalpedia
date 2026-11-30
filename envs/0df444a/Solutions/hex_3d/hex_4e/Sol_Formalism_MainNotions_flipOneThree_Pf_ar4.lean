-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.ar4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:13:43.147387+00:00
-- url     : https://prove2.me/submissions/79d2f7ae-f87d-4467-930f-2dbc93a0c3e0

import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
import Definitions.hex_8d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OddTops
import Theorems.hex_4d.hex_76.Thm_Formalism_MainNotions_flipOneThree_Pf_mod2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {n x g d nx y : ℕ} (hx : x < n) (hd : d < n) (hg : g ≤ d) (h1 : (x + g) % n = nx)
    (h : (x + d) % n = y) : (nx + (d - g)) % n = y := by
  rcases mod2 (a := x + d) (n := n) (by omega) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases mod2 (a := x + g) (n := n) (by omega) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
  rcases mod2 (a := nx + (d - g)) (n := n) (by omega) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> omega
end Formalism.MainNotions.flipOneThree.Pf
