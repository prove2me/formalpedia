-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.count_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:32:17.350503+00:00
-- url     : https://prove2.me/submissions/cb5beeb5-23a2-4c9f-ba72-6779ab52c2c0

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq
import Theorems.hex_29.hex_65.Thm_DiscreteGroups_sglob_DzDig_ee_pos
import Theorems.hex_7b.hex_b4.Thm_DiscreteGroups_sglob_DzDig_N_pos
import Theorems.hex_f4.hex_c3.Thm_DiscreteGroups_sglob_DzDig_e_mul_dsum
import Theorems.hex_0d.hex_ce.Thm_DiscreteGroups_sglob_DzDig_mod_shift
import Theorems.hex_ac.hex_1a.Thm_DiscreteGroups_sglob_DzDig_point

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
theorem _root_.solution {p n x b : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (hx : x < p ^ n - 1) (hb : b < p - 1) :
    Stick.dsum p ((x + b * ee p n) % (p ^ n - 1)) + (p - 1) * cnt p n x (p - 1 - b)
      = Stick.dsum p x + n * b := by
  have he := ee_pos (p := p) hn
  have hN := N_eq (n := n) hp
  have hNpos := N_pos hp hn
  have h1 := e_mul_dsum hp (Nat.mod_lt (x + b * ee p n) hNpos)
  have h2 := e_mul_dsum hp hx
  have h3 : ∑ i ∈ range n, p ^ i * ((x + b * ee p n) % (p ^ n - 1)) % (p ^ n - 1)
      + (p - 1) * ee p n * cnt p n x (p - 1 - b)
      = ∑ i ∈ range n, p ^ i * x % (p ^ n - 1) + n * (b * ee p n) := by
    unfold cnt
    rw [card_filter, mul_sum, ← sum_add_distrib]
    have : n * (b * ee p n) = ∑ i ∈ range n, b * ee p n := by simp
    rw [this, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mod_shift hp i, hN]
    exact point he (Nat.mod_lt _ (by rw [← hN]; exact hNpos)) hb
  apply Nat.eq_of_mul_eq_mul_left he
  calc ee p n * (Stick.dsum p ((x + b * ee p n) % (p ^ n - 1)) + (p - 1) * cnt p n x (p - 1 - b))
      = ee p n * Stick.dsum p ((x + b * ee p n) % (p ^ n - 1))
          + (p - 1) * ee p n * cnt p n x (p - 1 - b) := by ring
    _ = ∑ i ∈ range n, p ^ i * x % (p ^ n - 1) + n * (b * ee p n) := by rw [h1, h3]
    _ = ee p n * Stick.dsum p x + n * (b * ee p n) := by rw [h2]
    _ = ee p n * (Stick.dsum p x + n * b) := by ring
end DiscreteGroups.sglob.DzDig
