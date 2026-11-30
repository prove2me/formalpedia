-- Prove2me | solution 1 for Erdos274.ApexCharging.apex_eq_mem_defect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:28.611541+00:00
-- url     : https://prove2.me/submissions/c8d4284d-9e61-4bb4-87b2-27f7d38d153c

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_05.hex_43.Thm_Erdos274_ApexCharging_mem_up_of_mem
public import Theorems.hex_a6.hex_fe.Thm_Erdos274_ApexCharging_apexJ_mem_defect
public import Theorems.hex_a2.hex_50.Thm_Erdos274_ExpWeight_add_mem_shift


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
namespace Erdos274.ApexCharging
theorem _root_.solution {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h h' : ι → ℕ} (hh : h ∈ H₀) (hh' : h' ∈ H₀)
    (heq : h + Pi.single j 1 = h' + Pi.single i t) :
    h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) :=
  apexJ_mem_defect hH₀ hij ht hh (heq ▸ add_mem_shift (mem_up_of_mem hh'))
end Erdos274.ApexCharging
