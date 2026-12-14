-- Prove2me | Definitions.hex_5a.hex_78.Def_WSubmissionThreeSumBlockSourceTableLayout
-- name    : WSubmissionThreeSumBlockSourceTableLayout
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:56:00.643283+00:00
-- url     : https://prove2.me/theorems/5a781a4f-08a7-5dc5-90e5-78e92ea8aa4c
-- title:
--   W module Submission.ThreeSum.BlockSourceTableLayout
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0f.hex_e7.Def_WSubmissionThreeSumSourceTableLayout
import Definitions.hex_a6.hex_36.Def_WSubmissionThreeSumBlockIndexedQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Compact source arrays in the unchanged block-query coordinate system -/

namespace ThreeSum.BlockSourceTableLayout

open SubsetAddress BlockIndex BlockEncoding BlockRows GlobalEncoding

def sets (h J cut i : ℕ) : Finset (Coord J (512*h)) :=
  unindexSet (SourceTableLayout.setAt (J*(512*h)) cut i)

theorem mask_sets {h J cut i : ℕ} (hi : i < downsetCap (J*(512*h)) cut) :
    subsetMask (indexSet (sets h J cut i)) = SourceTableLayout.maskAt (J*(512*h)) cut i := by
  rw [sets,index_unindex,SourceTableLayout.subsetMask_setAt hi]

theorem sets_subsetRank {h J cut : ℕ} (S : Finset (Coord J (512*h)))
    (hS : S.card ≤ cut) :
    sets h J cut (subsetRank (indexSet S)) = S := by
  rw [sets,SourceTableLayout.setAt_subsetRank (indexSet S) (by simpa using hS),unindex_index]

theorem left_tableAt {β : Type*} [Fintype β] [DecidableEq β]
    {h J cut base : ℕ} {μ : ℕ → ℤ}
    (P : ℤ) (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J)
    (hread : ∀ i < downsetCap (J*(512*h)) cut,
      μ (base+i) = (leftWeights (outputOccurrences q) P B b (sets h J cut i) : ℤ)) :
    LightZetaCell.TableAt μ base cut (BlockIndexedQuery.leftSource P B b q) := by
  apply SourceTableLayout.tableAt_of_setAt
  exact hread

theorem right_tableAt {β : Type*} [Fintype β] [DecidableEq β]
    {h J cut base : ℕ} {μ : ℕ → ℤ}
    (P shift : ℤ) (C : Finset β) (c : β → ℤ) (q : GlobalOutput h J)
    (hread : ∀ i < downsetCap (J*(512*h)) cut,
      μ (base+i) = (rightWeights (outputOccurrences q) P shift C c (sets h J cut i) : ℤ)) :
    LightZetaCell.TableAt μ base cut (BlockIndexedQuery.rightSource P shift C c q) := by
  apply SourceTableLayout.tableAt_of_setAt
  exact hread

end ThreeSum.BlockSourceTableLayout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


