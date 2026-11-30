-- Prove2me | Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
-- name    : Erdos274_Arithmetic_PrimeOrder
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:49:13.364539+00:00
-- url     : https://prove2.me/theorems/b1054e3f-5083-49db-9eb4-29ab7d8a083f
-- title:
--   Prime Order
-- statement:
--   Definitions and structural lemmas for Prime Order, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace PrimeOrder
open Finset
noncomputable def ordMod (p q : ℕ) : ℕ := orderOf (q : ZMod p)
noncomputable def piBelow (p : ℕ) : ℚ := mertensProd p.primesBelow
noncomputable def sOrd (p : ℕ) : ℚ := ∑ q ∈ p.primesBelow, ((q : ℚ) ^ ordMod p q)⁻¹
noncomputable def sOrdSq (p : ℕ) : ℚ :=
  ∑ q ∈ p.primesBelow, ((q : ℚ) ^ (2 * ordMod p q))⁻¹
noncomputable def lambdaBelow (p : ℕ) : ℚ := ∏ q ∈ p.primesBelow, (q : ℚ) / (q + 1)
noncomputable def tauOrd (p : ℕ) : ℚ := sOrd p - lambdaBelow p * sOrdSq p
noncomputable def rangeBound (a b : ℕ) : ℚ :=
  ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 2)⁻¹) (((a : ℚ) + 1)⁻¹)
noncomputable def rangeBound3 (a b : ℕ) : ℚ :=
  ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 3)⁻¹) (((a : ℚ) + 1)⁻¹)
end PrimeOrder
end Erdos274


