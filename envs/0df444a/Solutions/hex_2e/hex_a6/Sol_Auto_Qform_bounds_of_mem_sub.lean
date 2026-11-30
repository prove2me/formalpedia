-- Prove2me | solution 1 for Auto.Qform_bounds_of_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:35:43.176874+00:00
-- url     : https://prove2.me/submissions/a4bb27f5-f495-4e40-b62f-4c469da77865

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_25.hex_4a.Thm_Auto_Qform_bounds_of_far_pointwise

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped Pointwise
namespace Auto
theorem _root_.solution {w d : ℝ} (hw : 0 < w) (hd : 11 * w ≤ d) {I J : Set ℝ}
    (hIJ : ∀ s ∈ I, ∀ t ∈ J, d - w ≤ |s - t| ∧ |s - t| ≤ d + w) :
    ∀ ξ ∈ capSector w I - capSector w J,
      (1 / 2) * d ^ 2 ≤ -Qform ξ ∧ -Qform ξ ≤ 5 * d ^ 2 := by
  rintro ξ hξ
  obtain ⟨p, ⟨r, t, u, hr, hr2, ht, hu, rfl⟩, q, ⟨r', t', u', hr', hr'2, ht', hu', rfl⟩, rfl⟩ :=
    Set.mem_sub.mp hξ
  obtain ⟨hlo, hhi⟩ := hIJ t ht t' ht'
  exact Qform_bounds_of_far_pointwise hw hd hr hr2 hr' hr'2 hu hu' hlo hhi
end Auto
