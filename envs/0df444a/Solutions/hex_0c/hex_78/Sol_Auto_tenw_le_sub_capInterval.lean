-- Prove2me | solution 1 for Auto.tenw_le_sub_capInterval
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:18:41.719341+00:00
-- url     : https://prove2.me/submissions/c3829371-7664-4636-8fae-15afd737c1dd

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace

theorem solution {w t t' : ℝ} (hw : 0 < w) (hsep : 11 * w ≤ |t - t'|) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t', 10 * w ≤ |s - s'| := by
  intro s hs s' hs'
  simp only [capInterval, Set.mem_Icc] at hs hs'
  have h1 : |s - t| ≤ w / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |s' - t'| ≤ w / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have key : |t - t'| ≤ |s - s'| + |s - t| + |s' - t'| := by
    calc |t - t'| = |(s - s') - (s - t) + (s' - t')| := by ring_nf
      _ ≤ |(s - s') - (s - t)| + |s' - t'| := abs_add_le _ _
      _ ≤ |s - s'| + |s - t| + |s' - t'| := by gcongr; exact abs_sub _ _
  linarith
