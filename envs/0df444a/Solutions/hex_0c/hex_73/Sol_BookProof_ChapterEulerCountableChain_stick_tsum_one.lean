-- Prove2me | solution 1 for BookProof.ChapterEulerCountableChain.stick_tsum_one
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T06:44:36.370729+00:00
-- url     : https://prove2.me/submissions/efe908db-14df-4368-9720-ea6e99de8d48

-- Generated from ChapterEulerCountableChain.lean — solution of BookProof.ChapterEulerCountableChain.stick_tsum_one
import Mathlib
import Definitions.hex_1a.hex_e9.Def_ChapterEulerCountableChain
import Theorems.hex_76.hex_95.Thm_BookProof_ChapterEulerCountableChain_stick_hasSum_one
open BookProof.ChapterEulerCountableChain



open scoped BigOperators
open Filter Topology

set_option maxHeartbeats 1000000 in
theorem solution (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n ∧ c n ≤ 1)
    (htail : Tendsto (stickTail c) atTop (𝓝 0)) :
    ∑' n, stickProb c n = 1 := (stick_hasSum_one c hc htail).tsum_eq
