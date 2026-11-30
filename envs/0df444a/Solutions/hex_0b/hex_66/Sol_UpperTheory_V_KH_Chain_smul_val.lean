-- Prove2me | solution 1 for UpperTheory.V.KH.Chain.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:01:26.185453+00:00
-- url     : https://prove2.me/submissions/8a1a8f18-c693-4425-a0df-0740b3e0da07

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
namespace UpperTheory.V.KH
namespace Chain
theorem _root_.solution {G P : Type} [Group G] [Preorder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· < ·)] {p : ℕ} (g : G) (c : Chain P p) (j : Fin (p + 1)) :
    (g • c).1 j = g • c.1 j := rfl
end Chain
end UpperTheory.V.KH
