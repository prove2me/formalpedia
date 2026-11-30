-- Prove2me | solution 1 for Komlos.mean_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:10:28.240098+00:00
-- url     : https://prove2.me/submissions/a0bfa6ab-257b-469d-abf0-d2933440c4b4

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Theorems.hex_c5.hex_6f.Thm_Komlos_sum_smul_mk
public import Theorems.hex_c5.hex_69.Thm_Komlos_mass_smul
public import Theorems.hex_99.hex_cc.Thm_Komlos_mean_smul
public import Theorems.hex_b3.hex_ff.Thm_Komlos_mean_sup_add_mean_inf
public import Theorems.hex_1e.hex_d2.Thm_Komlos_mean_tr


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
namespace Komlos
theorem _root_.solution (v : E) (P : E →₀ ℝ) : mean (split v P) = (mean P, splitBit v P) := by
  rw [mean, sum_split v P (fun y r ↦ r • y) (zero_smul ℝ)
    (by intro y r s; exact add_smul r s y), sum_smul_mk, sum_smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [mean_smul, mean_smul, ← smul_add, mean_sup_add_mean_inf, mean_tr, mean_tr]
    module
  · rw [mass_smul, mass_smul, splitBit, overlap]
    ring
end Komlos
