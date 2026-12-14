-- Prove2me | Definitions.hex_34.hex_aa.Def_WSubmissionThreeSumOriginalThreeSum
-- name    : WSubmissionThreeSumOriginalThreeSum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:28:17.865785+00:00
-- url     : https://prove2.me/theorems/34aad917-0b0e-54c5-9243-a34e6f52b1cd
-- title:
--   W module Submission.ThreeSum.OriginalThreeSum
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_9b.hex_c0.Def_WSubmissionThreeSumColoring
import Definitions.hex_3c.hex_fe.Def_WSubmissionThreeSumApspProgramsTasks
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_d2.hex_65.Def_WSubmissionThreeSumApspSpecSec3Problems
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Exact original-position semantics at the benchmark task boundary -/

namespace ThreeSum.OriginalThreeSum

open Light ThreeSumApsp.Spec

theorem distinct_iff_end {n : ℕ} (x : Fin n → ℤ) :
    Coloring.DistinctZeroSum x ↔ EndStatement.ThreeSum.yes x := by
  constructor
  · rintro ⟨i,j,k,hij,hik,hjk,hzero⟩
    exact ⟨i,j,k,hij,hjk,hik,hzero⟩
  · rintro ⟨i,j,k,hij,hjk,hik,hzero⟩
    exact ⟨i,j,k,hij,hik,hjk,hzero⟩

theorem flag_of_decision {n : ℕ} (x : Fin n → ℤ) {r : ℤ}
    (hbool : r=0 ∨ r=1) (hcorrect : r=1 ↔ Coloring.DistinctZeroSum x) :
    r=ThreeSumApsp.flag (ThreeSumApsp.ThreeSum x) := by
  by_cases hx : Coloring.DistinctZeroSum x
  · rw [ThreeSumApsp.flag_of ((distinct_iff_end x).mp hx)]
    exact hcorrect.mpr hx
  · rw [ThreeSumApsp.flag_of_not (fun h => hx ((distinct_iff_end x).mpr h))]
    rcases hbool with h | h
    · exact h
    · exact False.elim (hx (hcorrect.mp h))

theorem task_read {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (H : x.Pre μ fr) :
    ∀ i : Fin x.N, μ (x.a+i.val)=vecOf x.N x.X i := by
  intro i
  exact H.seg.getD (by rw [H.len]; exact i.isLt) 0

theorem task_bound {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (H : x.Pre μ fr) :
    ∀ i : Fin x.N, |vecOf x.N x.X i| ≤ (x.U : ℤ) := by
  intro i
  exact ThreeSumApsp.AbsLe.abs_getD_le (Int.natCast_nonneg _) H.le i.val

theorem task_post {x : VecInst} {μ ν : ℕ → ℤ} {fr : ℕ} {r : ℤ}
    (hbool : r=0 ∨ r=1) (hcorrect : r=1 ↔ Coloring.DistinctZeroSum (vecOf x.N x.X))
    (hkeep : Kept μ ν fr) : s3Task.Post x μ fr r ν :=
  ⟨flag_of_decision _ hbool hcorrect,hkeep⟩

end ThreeSum.OriginalThreeSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


