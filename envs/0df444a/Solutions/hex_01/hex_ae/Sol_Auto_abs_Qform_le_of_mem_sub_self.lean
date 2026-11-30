-- Prove2me | solution 1 for Auto.abs_Qform_le_of_mem_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:28:28.487439+00:00
-- url     : https://prove2.me/submissions/92a505a7-5e8f-4e50-9ad1-371b795e8225

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_8c.hex_45.Thm_Auto_abs_Qform_le_of_same_cap

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped Pointwise
namespace Auto
theorem _root_.solution {w : ℝ} (hw : 0 < w) {I : Set ℝ}
    (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ w) :
    ∀ ξ ∈ capSector w I - capSector w I, |Qform ξ| ≤ 6 * w ^ 2 := by
  rintro ξ hξ
  obtain ⟨p, ⟨r, t, u, hr, hr2, ht, hu, rfl⟩, q, ⟨r', t', u', hr', hr'2, ht', hu', rfl⟩, rfl⟩ :=
    Set.mem_sub.mp hξ
  exact abs_Qform_le_of_same_cap hw hr hr2 hr' hr'2 hu hu' (hI t ht t' ht')
end Auto
