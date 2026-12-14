-- Prove2me | Definitions.hex_89.hex_73.Def_WSubmissionThreeSumTernaryWantedBatchInverse
-- name    : WSubmissionThreeSumTernaryWantedBatchInverse
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:00:41.37198+00:00
-- url     : https://prove2.me/theorems/8973eb20-69fc-581c-af3f-09573d8ed542
-- title:
--   W module Submission.ThreeSum.TernaryWantedBatchInverse
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_be.hex_96.Def_WSubmissionThreeSumTernaryWantedBatchProvenance
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.TernaryWantedBatchInverse
open TernaryWantedBatchProvenance

theorem exists_decode (P R S J : ℕ) (raws : List ℤ) (words maps : List ℕ)
    (targets : ℕ→ℤ) (positions : ℕ→ℕ) (n : ℕ) (d : Descriptor)
    (hd : d∈descriptors P J raws targets n) :
    ∃ j : Fin (TernaryWantedBatchIndex.entries P R S J raws words maps targets positions n).length,
      decode P R S J raws words maps targets positions n j=d := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
  have hl := congrArg List.length (mapped_entries P R S J raws words maps targets positions n)
  simp only [List.length_map] at hl
  refine ⟨⟨i.val,by simpa only [←hl] using i.isLt⟩,?_⟩
  exact hi

end ThreeSum.TernaryWantedBatchInverse
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


