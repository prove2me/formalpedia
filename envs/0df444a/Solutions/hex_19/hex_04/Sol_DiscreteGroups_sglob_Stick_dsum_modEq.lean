-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:21.75324+00:00
-- url     : https://prove2.me/submissions/f75f7416-7dcf-47c8-a955-4f2e5542fb8e

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Theorems.hex_31.hex_d5.Thm_DiscreteGroups_sglob_Stick_dsum_legendre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : dsum p a ≡ a [MOD p - 1] := by
  have h := dsum_legendre hp a a (Nat.lt_pow_self (by omega))
  unfold Nat.ModEq
  conv_rhs => rw [← h]
  rw [Nat.mul_add_mod]
end DiscreteGroups.sglob.Stick
