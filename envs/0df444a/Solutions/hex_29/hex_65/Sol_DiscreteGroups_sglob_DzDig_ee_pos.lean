-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.ee_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:49:09.39103+00:00
-- url     : https://prove2.me/submissions/3af032c0-3a1e-49fd-b92d-1aed1e9f78a9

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
theorem _root_.solution {p n : ℕ} (hn : 1 ≤ n) : 0 < ee p n := by
  unfold ee
  calc 0 < 1 := one_pos
    _ = p ^ 0 := (pow_zero p).symm
    _ ≤ ∑ j ∈ range n, p ^ j :=
        single_le_sum (f := fun j => p ^ j) (fun j _ => Nat.zero_le _) (by simp; omega)
end DiscreteGroups.sglob.DzDig
