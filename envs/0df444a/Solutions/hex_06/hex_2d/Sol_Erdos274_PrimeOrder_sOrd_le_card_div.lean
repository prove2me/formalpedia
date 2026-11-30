-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_le_card_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:30.429998+00:00
-- url     : https://prove2.me/submissions/05401389-d450-4e46-a742-5e5c77dd787f

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_19.hex_fd.Thm_Erdos274_PrimeOrder_lt_pow_ordMod

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p : ℕ} (hp : p.Prime) :
    sOrd p ≤ (p.primesBelow.card : ℚ) / ((p : ℚ) + 1) := by
  have hp0 : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hterm : ∀ q ∈ p.primesBelow, ((q : ℚ) ^ ordMod p q)⁻¹ ≤ ((p : ℚ) + 1)⁻¹ := by
    intro q hq
    have hlt := lt_pow_ordMod hp (Nat.prime_of_mem_primesBelow hq)
      (Nat.lt_of_mem_primesBelow hq)
    have hge : (p : ℚ) + 1 ≤ (q : ℚ) ^ ordMod p q := by
      have hn : (p + 1 : ℕ) ≤ q ^ ordMod p q := hlt
      exact_mod_cast hn
    rw [inv_le_inv₀ (lt_of_lt_of_le hp0 hge) hp0]
    exact hge
  calc sOrd p ≤ ∑ _q ∈ p.primesBelow, ((p : ℚ) + 1)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (p.primesBelow.card : ℚ) / ((p : ℚ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
end Erdos274.PrimeOrder
