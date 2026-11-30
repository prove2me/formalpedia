-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:53:20.266752+00:00
-- url     : https://prove2.me/submissions/116fd259-ed92-4afe-b3e0-d9e59c9d815a

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Theorems.hex_b9.hex_c7.Thm_DiscreteGroups_sglob_Stick_dsum_rec
import Theorems.hex_d9.hex_57.Thm_DiscreteGroups_sglob_Stick_dsum_zero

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
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) (f a : ℕ) (ha : a ≤ p ^ f - 1) :
    dsum p a + dsum p (p ^ f - 1 - a) = f * (p - 1) := by
  induction f generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst this
    simp [dsum_zero]
  | succ f ih =>
    have hq : 0 < p ^ f := pow_pos (by omega) f
    have hpq : p ^ (f + 1) = p * p ^ f := by rw [pow_succ, mul_comm]
    have hpos : 0 < p * p ^ f := Nat.mul_pos (by omega) hq
    have hx : a / p < p ^ f := by
      apply Nat.div_lt_of_lt_mul
      omega
    have hr : a % p < p := Nat.mod_lt _ (by omega)
    have hc : p ^ (f + 1) - 1 - a = p * (p ^ f - 1 - a / p) + (p - 1 - a % p) := by
      have h3 := Nat.div_add_mod a p
      obtain ⟨y, hy⟩ : ∃ y, p ^ f = a / p + 1 + y := ⟨p ^ f - 1 - a / p, by omega⟩
      have h5 : p ^ f - 1 - a / p = y := by omega
      rw [h5, hpq, hy]
      have h6 : p * (a / p + 1 + y) = p * (a / p) + p + p * y := by ring
      omega
    have h1 := ih (a / p) (by omega)
    rw [dsum_rec hp a, dsum_rec hp (p ^ (f + 1) - 1 - a), hc, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : p - 1 - a % p < p), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega : p - 1 - a % p < p), add_zero, add_mul, one_mul]
    omega
end DiscreteGroups.sglob.Stick
