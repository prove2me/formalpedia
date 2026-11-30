-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:20.953909+00:00
-- url     : https://prove2.me/submissions/2c654aec-2f02-420a-a649-4af7852e9481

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
theorem _root_.solution {p : ℕ} (k : ℕ → ℕ) (hk : ∀ q ∈ p.primesBelow, k q ≤ ordMod p q) :
    sOrd p ≤ ∑ q ∈ p.primesBelow, ((q : ℚ) ^ k q)⁻¹ := by
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hq0 : (0 : ℚ) < (q : ℚ) := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow hq).pos
  have h1 : (1 : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow hq).one_lt.le
  have hle : (q : ℚ) ^ k q ≤ (q : ℚ) ^ ordMod p q := pow_le_pow_right₀ h1 (hk q hq)
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact hle
end Erdos274.PrimeOrder
