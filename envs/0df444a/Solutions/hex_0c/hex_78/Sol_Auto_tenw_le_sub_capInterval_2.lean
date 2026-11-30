-- Prove2me | solution 2 for Auto.tenw_le_sub_capInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:32:02.011028+00:00
-- url     : https://prove2.me/submissions/9ec23428-412b-4f19-94bd-4bd11abc7621

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_ab.hex_55.Thm_Auto_sub_bounds_capInterval

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {w t t' : ℝ} (hw : 0 < w) (hsep : 11 * w ≤ |t - t'|) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t', 10 * w ≤ |s - s'| := by
  intro s hs s' hs'
  have := (sub_bounds_capInterval hw s hs s' hs').1
  linarith
end Auto
