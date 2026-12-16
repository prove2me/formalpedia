-- Prove2me | solution 1 for Sublemma.MO.mo_90824
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:57:46.959277+00:00
-- url     : https://prove2.me/submissions/549077eb-b02b-47a8-a585-7336601d5e83

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_c6.hex_93.Def_Sublemma_Defs_mo_90824

set_option autoImplicit false

open Sublemma.Defs.mo_90824
open Problem

theorem solution : Phi4 = 1 / 2 := by
  have lower : ∀ p, IsConvexQuad p → (1 / 2 : ℝ) ≤ maxTri p / area4 p := by
    intro p hp
    rcases hp with ⟨h0, h1, h2, h3⟩
    have cyc : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by unfold cross; ring
    have sum : cross (p 0) (p 1) (p 2) + cross (p 0) (p 2) (p 3) = 2 * area4 p := by unfold cross area4; ring
    have pos : 0 < area4 p := by rw [cyc] at sum; linarith
    have a : triArea (p 0) (p 1) (p 2) ≤ maxTri p := le_trans (le_max_left _ _) (le_max_left _ _)
    have b : triArea (p 0) (p 2) (p 3) ≤ maxTri p := le_trans (le_max_left _ _) (le_max_right _ _)
    unfold triArea at a b
    rw [abs_of_pos h0] at a
    rw [cyc, abs_of_pos h2] at b
    apply (le_div_iff₀ pos).2
    rw [cyc] at sum
    linarith
  let sq : Fin 4 → ℝ × ℝ := ![(0,0), (1,0), (1,1), (0,1)]
  have s0 : sq 0 = (0,0) := rfl
  have s1 : sq 1 = (1,0) := rfl
  have s2 : sq 2 = (1,1) := rfl
  have s3 : sq 3 = (0,1) := rfl
  have sqc : IsConvexQuad sq := by norm_num [IsConvexQuad, s0, s1, s2, s3, cross]
  have sqv : maxTri sq / area4 sq = (1 / 2 : ℝ) := by norm_num [maxTri, triArea, area4, s0, s1, s2, s3, cross]
  unfold Phi4
  apply le_antisymm
  · apply csInf_le
    · exact ⟨1/2, by rintro r ⟨p, hp, rfl⟩; exact lower p hp⟩
    · exact ⟨sq, sqc, sqv.symm⟩
  · apply le_csInf
    · exact ⟨1/2, sq, sqc, sqv.symm⟩
    · rintro r ⟨p, hp, rfl⟩
      exact lower p hp
