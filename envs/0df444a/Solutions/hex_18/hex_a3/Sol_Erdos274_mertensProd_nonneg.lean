-- Prove2me | solution 1 for Erdos274.mertensProd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:05.253819+00:00
-- url     : https://prove2.me/submissions/34b29c90-8dfe-40df-8024-15cda34fc1bb

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Theorems.hex_ae.hex_93.Thm_Erdos274_mertensProd_factor_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) : 0 ≤ mertensProd Q :=
  Finset.prod_nonneg fun q hq ↦ mertensProd_factor_nonneg (hQ q hq)
end Erdos274
