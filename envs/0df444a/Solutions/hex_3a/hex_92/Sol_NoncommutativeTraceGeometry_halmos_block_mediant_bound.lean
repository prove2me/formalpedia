-- Prove2me | solution 1 for NoncommutativeTraceGeometry.halmos_block_mediant_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:14:38.033732+00:00
-- url     : https://prove2.me/submissions/13c67483-8714-46cf-b420-e2343f4ed31c

import Mathlib
import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution
    (N D : Int) (blocks : List (Int × Int))
    (hblocks : ∀ b ∈ blocks, D * b.1 ≤ N * b.2) :
    D * sumPairsFirst blocks ≤ N * sumPairsSecond blocks := by
  induction blocks with
  | nil => simp [sumPairsFirst, sumPairsSecond]
  | cons b rest ih =>
    obtain ⟨a, c⟩ := b
    have h1 := hblocks (a, c) (by simp)
    have h2 := ih (fun b hb => hblocks b (by simp [hb]))
    simp only [sumPairsFirst, sumPairsSecond] at *
    nlinarith
