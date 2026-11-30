-- Prove2me | solution 1 for BookProof.ChapterSoftmaxTemperatureMonotone.scoreSoftmax_max_ge_inv_card
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:45:13.015076+00:00
-- url     : https://prove2.me/submissions/7329f3f1-c1cc-48b7-b422-6dcbec931b23

-- Generated from ChapterSoftmaxTemperatureMonotone.lean — solution of BookProof.ChapterSoftmaxTemperatureMonotone.scoreSoftmax_max_ge_inv_card
import Mathlib
import Definitions.hex_62.hex_22.Def_ChapterSoftmaxTemperatureMonotone
import Theorems.hex_8a.hex_4d.Thm_BookProof_ChapterSoftmaxTemperatureMonotone_scoreSoftmax_max_ge_of_le
import Theorems.hex_f3.hex_e1.Thm_BookProof_ChapterSoftmaxSharpness_scoreSoftmax_zero
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxTemperatureMonotone



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {beta : ℝ} (hb : 0 ≤ beta) (s : Fin m → ℝ) (j : Fin m)
    (hmax : ∀ l, s l ≤ s j) : 1 / (m : ℝ) ≤ scoreSoftmax beta s j := by

  have h := scoreSoftmax_max_ge_of_le hb s j hmax
  rwa [scoreSoftmax_zero] at h
