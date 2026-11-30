-- Prove2me | solution 1 for Erdos274.PrimeOrder.lt_pow_ordMod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:18.78211+00:00
-- url     : https://prove2.me/submissions/950c3e0e-19f2-460c-8148-8621dec2ee7e

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_e6.hex_57.Thm_Erdos274_PrimeOrder_ordMod_pos_of_mem

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    p < q ^ ordMod p q := by
  have : Fact p.Prime := ⟨hp⟩
  have hord : 0 < ordMod p q :=
    ordMod_pos_of_mem hp (Nat.mem_primesBelow.mpr ⟨hqp, hq⟩)
  have hpow1 : 1 ≤ q ^ ordMod p q := Nat.one_le_pow _ _ hq.pos
  have h1 : ((q : ℕ) : ZMod p) ^ ordMod p q = 1 := pow_orderOf_eq_one _
  have h2 : ((q ^ ordMod p q : ℕ) : ZMod p) = 1 := by push_cast; exact h1
  have h3 : ((q ^ ordMod p q - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hpow1, h2, Nat.cast_one, sub_self]
  have h4 : p ∣ q ^ ordMod p q - 1 := (ZMod.natCast_eq_zero_iff _ _).mp h3
  have h5 : 1 < q ^ ordMod p q := Nat.one_lt_pow hord.ne' hq.one_lt
  have h6 := Nat.le_of_dvd (by omega) h4
  omega
end Erdos274.PrimeOrder
