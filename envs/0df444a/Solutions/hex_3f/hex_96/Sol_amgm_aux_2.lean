-- Prove2me | solution 2 for amgm_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:50.948129+00:00
-- url     : https://prove2.me/submissions/a87d6d45-3e82-42f9-9d67-329e018c577d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
theorem _root_.solution {g h M X Y : ℝ} (hg : 0 < g) :
    -(h ^ 2 * M ^ 2 / (4 * g)) * X ^ 2 ≤ g * Y ^ 2 - h * M * Y * X := by
  have : g * Y ^ 2 - h * M * Y * X + h ^ 2 * M ^ 2 / (4 * g) * X ^ 2 =
      (2 * g * Y - h * M * X) ^ 2 / (4 * g) := by field_simp; ring
  have h2 : 0 ≤ (2 * g * Y - h * M * X) ^ 2 / (4 * g) := by positivity
  linarith
