-- Prove2me | solution 1 for BookProof.CarlemanSimplex.sBd_subset_simplexF
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-07T23:05:51.918246+00:00
-- url     : https://prove2.me/submissions/58953608-e0d8-4e86-bbab-27554787d79b

-- Generated from ChapterCarlemanSimplex.lean — solution of BookProof.CarlemanSimplex.sBd_subset_simplexF
import Mathlib
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Theorems.hex_df.hex_ad.Thm_BookProof_CarlemanSimplex_mem_simplexF
import Theorems.hex_3c.hex_fc.Thm_BookProof_CarlemanSimplex_mem_sBd
import Definitions.hex_81.hex_6a.Def_ChapterHermiteCarlemanEsaPromoted
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
open BookProof.CarlemanSimplex




open Finset
open BookProof.HermiteCarleman BookProof.CarlemanTwoStep

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (d N k : ℕ) : sBd d N k ⊆ simplexF d N := by

  intro a ha
  rw [mem_sBd] at ha
  exact mem_simplexF.mpr ha.1
