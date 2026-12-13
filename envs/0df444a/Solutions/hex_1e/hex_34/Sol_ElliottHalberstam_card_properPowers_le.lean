-- Prove2me | solution 1 for ElliottHalberstam.card_properPowers_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:09:41.712212+00:00
-- url     : https://prove2.me/submissions/996ec3c3-d279-4435-8f2e-1237f18869c2

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem le_kroot {k X m : ℕ} (hk : k ≠ 0) (h : m ^ k ≤ X) : m ≤ kroot k X :=
  Nat.le_findGreatest ((Nat.le_self_pow hk m).trans h) h

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution (X q : ℕ) (a : ZMod q) :
    #(properPowers X q a) ≤
      ∑ k ∈ Icc 2 (Nat.log 2 X), #{m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a} := by
  have hsub : properPowers X q a ⊆ (Icc 2 (Nat.log 2 X)).biUnion fun k ↦
      ({m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a}).image (· ^ k) := by
    intro n hn
    rw [properPowers, mem_filter, mem_Ioc] at hn
    obtain ⟨⟨-, hnX⟩, ⟨hna, hnp⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hk1 : k ≠ 1 := fun h ↦ hnp (by rw [h, pow_one]; exact hp)
    have hk0 : k ≠ 0 := by omega
    have hkL : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hnX)
    refine mem_biUnion.2 ⟨k, mem_Icc.2 ⟨by omega, hkL⟩, mem_image.2 ⟨p, ?_, rfl⟩⟩
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_lt.le, le_kroot hk0 hnX⟩, hna⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun k _ ↦ card_image_le))
