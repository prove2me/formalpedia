-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_RepPf_min__congr_7c769a257ba4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:49:04.101231+00:00
-- url     : https://prove2.me/submissions/91be0b7f-94a0-405b-83b2-3d449181bf82

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {s t : Finset (Fin n)} (h : s.Nonempty) (h' : t.Nonempty) (e : s = t) :
    s.min' h = t.min' h' := by
  subst e; rfl
end LateralTheory.DivDb.RepPf
