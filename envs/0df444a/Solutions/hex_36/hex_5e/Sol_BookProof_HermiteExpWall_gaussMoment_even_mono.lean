-- Prove2me | solution 1 for BookProof.HermiteExpWall.gaussMoment_even_mono
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:01:36.644834+00:00
-- url     : https://prove2.me/submissions/5ddd7b9c-dcb8-4d0a-8412-d715587b6b09

-- Generated from ChapterHermiteExpWall.lean — solution of BookProof.HermiteExpWall.gaussMoment_even_mono
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Theorems.hex_5d.hex_e1.Thm_BookProof_HermiteExpWall_gaussMoment_step
import Theorems.hex_fe.hex_b0.Thm_BookProof_HermiteExpWall_gaussMoment_even_pos
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteExpWall




open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution {m n : ℕ} (h : m ≤ n) :
    gaussMoment (2 * m) ≤ gaussMoment (2 * n) := by

  induction n with
  | zero => simp_all
  | succ n ih =>
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · have hpos := gaussMoment_even_pos n
        have hstep : gaussMoment (2 * n) ≤ gaussMoment (2 * (n + 1)) := by
          rw [show 2 * (n + 1) = 2 * n + 2 by ring, gaussMoment_step]
          nlinarith [hpos, Nat.cast_nonneg (α := ℝ) (2 * n)]
        exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) hstep
      · rw [le_antisymm h hge]
