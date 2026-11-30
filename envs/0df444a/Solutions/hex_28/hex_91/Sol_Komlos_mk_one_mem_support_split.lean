-- Prove2me | solution 1 for Komlos.mk_one_mem_support_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:02:11.273169+00:00
-- url     : https://prove2.me/submissions/8595cb73-9027-442e-aac6-6e72ea6d4dea

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]
namespace Komlos
theorem _root_.solution {P : E →₀ ℝ} (hP : ∀ x, 0 ≤ P x) (v x : E) :
    (x, 1) ∈ (split v P).support ↔ x + v ∈ P.support ∧ x - v ∈ P.support := by
  simp only [Finsupp.mem_support_iff, split_apply_one]
  grind [hP (x + v), hP (x - v)]
end Komlos
