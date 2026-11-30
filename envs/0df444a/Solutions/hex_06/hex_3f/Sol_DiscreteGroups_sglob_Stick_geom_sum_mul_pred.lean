-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.geom_sum_mul_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:20.559819+00:00
-- url     : https://prove2.me/submissions/b5d728f8-4cce-418f-b7cb-0204dbbfd64b

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits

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
theorem _root_.solution (p f : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ∑ i ∈ Finset.range f, p ^ i = p ^ f - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction f with
  | zero => simp
  | succ f ih =>
    have hq : 0 < (k + 1) ^ f := pow_pos (by omega) f
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have : (k + 1) ^ f * (k + 1) = k * (k + 1) ^ f + (k + 1) ^ f := by ring
    omega
end DiscreteGroups.sglob.Stick
