-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.natCast_not_mem_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:43:41.946062+00:00
-- url     : https://prove2.me/submissions/21707433-a19e-4320-bb8b-d05be230249b

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open NumberField IsDedekindDomain nonZeroDivisors
universe u
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] {k : Type*}
    [Field k] [Fintype k] (ι : k →+* A ⧸ P) {n : ℕ} (hn : n ∣ Fintype.card k - 1) :
    (n : A) ∉ P := by
  intro hmem
  have h0 : (n : A ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  obtain ⟨m, hm⟩ := hn
  have hq : ((Fintype.card k : ℕ) : A ⧸ P) = 0 := by
    rw [← map_natCast ι, Nat.cast_card_eq_zero, map_zero]
  have hpos : 1 ≤ Fintype.card k := Fintype.card_pos
  have h1 : ((Fintype.card k - 1 : ℕ) : A ⧸ P) = 0 := by
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have h2 : ((Fintype.card k - 1 + 1 : ℕ) : A ⧸ P) = 1 := by
    rw [Nat.cast_add, h1, Nat.cast_one, zero_add]
  rw [Nat.sub_add_cancel hpos, hq] at h2
  exact zero_ne_one h2
end DiscreteGroups.sglob.Stick
