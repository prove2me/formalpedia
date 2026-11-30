-- Prove2me | solution 1 for Erdos274.PrimeOrder.ordMod_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:50.351392+00:00
-- url     : https://prove2.me/submissions/94d51534-37d1-4b78-a481-41f793c82cd4

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) : 0 < ordMod p q := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (q : ZMod p) ≠ 0 := fun h ↦ hq ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hdvd : ordMod p q ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  have h2 := hp.two_le
  rcases Nat.eq_zero_or_pos (ordMod p q) with h0 | h
  · rw [h0] at hdvd
    have := Nat.eq_zero_of_zero_dvd hdvd
    omega
  · exact h
end Erdos274.PrimeOrder
