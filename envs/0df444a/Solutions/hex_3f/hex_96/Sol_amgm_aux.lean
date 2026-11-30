-- Prove2me | solution 1 for amgm_aux
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:33:53.959149+00:00
-- url     : https://prove2.me/submissions/bebfed34-3335-4c47-b392-1dcb6f312ce2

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

theorem solution {g h M X Y : ℝ} (hg : 0 < g) :
    -(h ^ 2 * M ^ 2 / (4 * g)) * X ^ 2 ≤ g * Y ^ 2 - h * M * Y * X := by
  have key : g * Y ^ 2 - h * M * Y * X + h ^ 2 * M ^ 2 / (4 * g) * X ^ 2 = (2 * g * Y - h * M * X) ^ 2 / (4 * g) := by
    field_simp
    ring
  have hnn : 0 ≤ (2 * g * Y - h * M * X) ^ 2 / (4 * g) := by positivity
  nlinarith [key, hnn]
