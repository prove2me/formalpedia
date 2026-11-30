-- Prove2me | solution 1 for Erdos274.one_le_mertensProd_factor_of_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:09.814942+00:00
-- url     : https://prove2.me/submissions/579f5bce-0538-4574-984d-726aab5fa3eb

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) :
    1 ≤ (q : ℚ) / (q - 1) := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]
  linarith
end Erdos274
