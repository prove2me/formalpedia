-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.mod_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:07:27.236133+00:00
-- url     : https://prove2.me/submissions/fe59744a-d06a-44a5-b6a2-4d31a5ea33d6

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_44.hex_44.Thm_DiscreteGroups_sglob_DzDig_pow_mul_ee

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
theorem _root_.solution {p n x b : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    p ^ i * ((x + b * ee p n) % (p ^ n - 1)) % (p ^ n - 1)
      = (p ^ i * x % (p ^ n - 1) + b * ee p n) % (p ^ n - 1) := by
  rw [Nat.mul_mod_mod, Nat.mod_add_mod]
  have h : p ^ i * (x + b * ee p n) = p ^ i * x + b * ee p n + (p ^ n - 1) * (b * ee p i) := by
    calc p ^ i * (x + b * ee p n) = p ^ i * x + b * (p ^ i * ee p n) := by ring
      _ = _ := by rw [pow_mul_ee hp i]; ring
  rw [h, Nat.add_mul_mod_self_left]
end DiscreteGroups.sglob.DzDig
