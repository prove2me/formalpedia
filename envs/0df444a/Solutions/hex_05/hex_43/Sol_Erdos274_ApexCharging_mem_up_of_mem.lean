-- Prove2me | solution 1 for Erdos274.ApexCharging.mem_up_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:12:07.109936+00:00
-- url     : https://prove2.me/submissions/2ecad38b-3ca0-4cc4-9d82-c0124579fae6

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
namespace Erdos274.ApexCharging
theorem _root_.solution {H : Set (ι → ℕ)} {h : ι → ℕ} (hh : h ∈ H) : h ∈ up H :=
  subset_upperClosure hh
end Erdos274.ApexCharging
