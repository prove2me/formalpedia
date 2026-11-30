-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.cnt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:52:28.486419+00:00
-- url     : https://prove2.me/submissions/1f13bba8-f422-405a-8896-9abb8802b629

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution (p n y : ℕ) : cnt p n y 0 = n := by
  unfold cnt
  rw [filter_true_of_mem (fun i _ => Nat.zero_le _), card_range]
end DiscreteGroups.sglob.DzDig
