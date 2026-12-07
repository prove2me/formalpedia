-- Prove2me | solution 2 for SCCThm8.toAdd_psiP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:23:01.136479+00:00
-- url     : https://prove2.me/submissions/db1d4af7-3e4e-46da-b881-ccd4251c265c

module
public import Definitions.hex_cb.hex_be.Def_SCCThm8_PowerRigidity
public import Definitions.hex_22.hex_f9.Def_SCCThm8_Counting
public import Definitions.hex_2c.hex_86.Def_SCCThm8_Degeneration
public import Definitions.hex_a6.hex_d0.Def_SCCThm8_PowerDegeneration
set_option autoImplicit true
@[expose] public section
public section
open SCCThm8
open Finset
theorem solution {m n : ℕ} (u : Fin m → Fin n → Multiplicative ℤ) (e : Fin m → Fin n → ℤ) :
    Multiplicative.toAdd (psiP u e) = ∑ j, ∑ i, e j i * Multiplicative.toAdd (u j i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
