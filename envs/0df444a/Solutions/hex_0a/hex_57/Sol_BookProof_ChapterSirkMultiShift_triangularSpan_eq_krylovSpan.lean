-- Prove2me | solution 1 for BookProof.ChapterSirkMultiShift.triangularSpan_eq_krylovSpan
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-10T07:47:07.52149+00:00
-- url     : https://prove2.me/submissions/edf9e399-925e-4b0f-8c0f-aa5dc01d8635

-- Generated from ChapterSirkMultiShift.lean — solution of BookProof.ChapterSirkMultiShift.triangularSpan_eq_krylovSpan
import Mathlib
import Definitions.hex_b6.hex_f7.Def_ChapterSirkMultiShift
import Theorems.hex_29.hex_70.Thm_BookProof_ChapterSirkMultiShift_seqSpan_mono
import Theorems.hex_f8.hex_b1.Thm_BookProof_ChapterSirkMultiShift_seqSpan_le_krylovSpan
import Theorems.hex_1a.hex_e1.Thm_BookProof_ChapterSirkMultiShift_pow_mem_seqSpan
open BookProof.ChapterSirkMultiShift











noncomputable section


open BookProof.ChapterH5

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]





variable {H : E →ₗ[K] E} {v : E}

set_option maxHeartbeats 1000000 in
theorem solution (u : ℕ → E)
    (hu : ∀ i, u i - (H ^ i) v ∈ krylovSpan H v i) (m : ℕ) :
    seqSpan (K := K) u m = krylovSpan H v m := by

  refine le_antisymm (seqSpan_le_krylovSpan u hu m) ?_
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i, hi, rfl⟩
  exact seqSpan_mono u (by omega) (pow_mem_seqSpan u hu i)
