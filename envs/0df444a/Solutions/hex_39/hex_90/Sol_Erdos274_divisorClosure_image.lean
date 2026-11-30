-- Prove2me | solution 1 for Erdos274.divisorClosure_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:50.376373+00:00
-- url     : https://prove2.me/submissions/7684db25-2d9c-494f-a636-564941f6efbe

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {α : Type*} (s : Finset α) (f : α → ℕ) :
    divisorClosure (s.image f) = s.biUnion fun j ↦ (f j).divisors := by
  classical
  ext d
  simp [divisorClosure]
end Erdos274
