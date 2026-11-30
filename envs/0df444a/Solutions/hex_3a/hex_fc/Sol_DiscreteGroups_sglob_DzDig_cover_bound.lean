-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.cover_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:49.523397+00:00
-- url     : https://prove2.me/submissions/06e51928-0e5a-4809-bf91-ab7ef86469b6

import Mathlib
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover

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
theorem _root_.solution (N e D : ℕ) :
    #((range N).filter (fun u => 0 < u * D % N ∧ u * D % N < e)) ≤ e - 1 := by
  rcases Nat.eq_zero_or_pos D with hD | hD0
  · subst hD; simp
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0; simp
  have hgpos : 0 < N.gcd D := Nat.gcd_pos_of_pos_right N hD0
  have hgN : N.gcd D ∣ N := Nat.gcd_dvd_left N D
  have hgD : N.gcd D ∣ D := Nat.gcd_dvd_right N D
  have hE : N / N.gcd D * N.gcd D = N := Nat.div_mul_cancel hgN
  have hEpos : 0 < N / N.gcd D := Nat.div_pos (Nat.le_of_dvd hNpos hgN) hgpos
  calc #((range N).filter (fun u => 0 < u * D % N ∧ u * D % N < e))
      ≤ #(((Ioc 0 (e - 1)).filter (fun a => N.gcd D ∣ a)) ×ˢ range (N.gcd D)) := by
        apply card_le_card_of_injOn (fun u => (u * D % N, u / (N / N.gcd D)))
        · intro u hu
          have hu' := mem_coe.mp hu
          rw [mem_filter, mem_range] at hu'
          simp only [mem_coe, mem_product, mem_filter, mem_Ioc, mem_range]
          refine ⟨⟨⟨hu'.2.1, by omega⟩, (Nat.dvd_mod_iff hgN).mpr (dvd_mul_of_dvd_right hgD u)⟩, ?_⟩
          rw [Nat.div_lt_iff_lt_mul hEpos, mul_comm, hE]
          exact hu'.1
        · intro u _ v _ huv
          simp only [Prod.mk.injEq] at huv
          have h1 : u * D ≡ v * D [MOD N] := huv.1
          have h2 : u % (N / N.gcd D) = v % (N / N.gcd D) := Nat.ModEq.cancel_right_div_gcd hNpos h1
          calc u = N / N.gcd D * (u / (N / N.gcd D)) + u % (N / N.gcd D) := (Nat.div_add_mod u _).symm
            _ = N / N.gcd D * (v / (N / N.gcd D)) + v % (N / N.gcd D) := by rw [huv.2, h2]
            _ = v := Nat.div_add_mod v _
    _ = (e - 1) / N.gcd D * N.gcd D := by
        rw [card_product, Nat.Ioc_filter_dvd_card_eq_div, card_range]
    _ ≤ e - 1 := Nat.div_mul_le_self _ _
end DiscreteGroups.sglob.DzDig
