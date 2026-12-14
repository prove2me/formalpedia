-- Prove2me | Definitions.hex_35.hex_0d.Def_WSubmissionThreeSumReportingHostCatalogSelection
-- name    : WSubmissionThreeSumReportingHostCatalogSelection
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:16:40.13679+00:00
-- url     : https://prove2.me/theorems/350db3b4-847a-5361-b232-4f6d61849948
-- title:
--   W module Submission.ThreeSum.ReportingHostCatalogSelection
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c0.hex_22.Def_WSubmissionThreeSumLightReportingCatalogIndex
import Definitions.hex_2d.hex_ee.Def_WSubmissionThreeSumLightReportingSuffixQueryIndexed
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact original valid-prefix selection from the complete physical catalog

The index is a proof witness for the actual unique stored mask pair. It is not
an argument supplied to the querying machine: the physical sorted lookup
recovers it from the two original prefix masks.
-/

namespace ThreeSum.ReportingHostCatalogSelection

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixCatalog ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog

theorem original_index {h J k : ℕ} (hk : k ≤ J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (hp : ValidPrefix q k pre) :
    ∃ i < count h k,
      preL h J k i = leftPrefix k (prefixRows (J := J) pre) ∧
      preR h J k i = rightPrefix k (outputRows q) (prefixRows (J := J) pre) := by
  obtain ⟨i,hi,hL,hR⟩ := exists_index (J := J) (ofValidPrefix hk q pre hp)
  exact ⟨i,by simpa only [count_eq_length] using hi,
    hL.trans (leftSet_ofValidPrefix hk q pre hp),
    hR.trans (rightSet_ofValidPrefix hk q pre hp)⟩

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

theorem selected_leaf {h J k i : ℕ} (hk : k ≤ J)
    (P shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (o : Occurrences h J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (ho : outputOccurrences q = o)
    (hL : preL h J k i = leftPrefix k (prefixRows (J := J) pre))
    (hR : preR h J k i = rightPrefix k (outputRows q) (prefixRows (J := J) pre)) :
    leafWeight (block_fit hk) (leftSourceOf o P B b) (rightSourceOf o P shift C c)
      (suffixStage J (512*h) k) (preL h J k i) (preR h J k i) =
      LightReportingSuffixBoxes.localLeaf hk P shift B C b c q pre := by
  unfold LightReportingSuffixBoxes.localLeaf
  rw [hL,hR,leftSource_eq,rightSource_eq,ho]
  rfl

theorem selected_box {μ : ℕ → ℤ} {h J k i boxCut boxBase : ℕ} (hk : k ≤ J)
    (P shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (o : Occurrences h J) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (ho : outputOccurrences q = o)
    (hi : i < count h k)
    (hL : preL h J k i = leftPrefix k (prefixRows (J := J) pre))
    (hR : preR h J k i = rightPrefix k (outputRows q) (prefixRows (J := J) pre))
    (hboxes : ∀ j < count h k, LightBoxStages.StoredThrough μ
      (boxBase+j*stride (suffixStage J (512*h) k) boxCut) boxCut
      (leafWeight (block_fit hk) (leftSourceOf o P B b) (rightSourceOf o P shift C c)
        (suffixStage J (512*h) k) (preL h J k j) (preR h J k j))
      (suffixStage J (512*h) k)) :
    LightBoxStages.StoredThrough μ (boxBase+i*stride (suffixStage J (512*h) k) boxCut)
      boxCut (LightReportingSuffixBoxes.localLeaf hk P shift B C b c q pre)
      (suffixStage J (512*h) k) := by
  rw [← selected_leaf hk P shift B C b c o q pre ho hL hR]
  exact hboxes i hi

theorem selected_box_end {N i boxBase boxCut V upper : ℕ} (hi : i < N)
    (hboxes : boxBase+N*stride V boxCut ≤ upper) :
    boxBase+i*stride V boxCut+(V+1)*downsetCap V boxCut ≤ upper := by
  have hm := Nat.mul_le_mul_right (stride V boxCut) (show i+1 ≤ N by omega)
  have hm' : i*stride V boxCut+stride V boxCut ≤ N*stride V boxCut := by
    simpa only [Nat.add_mul,Nat.one_mul] using hm
  change boxBase+i*stride V boxCut+stride V boxCut ≤ upper
  omega

end ThreeSum.ReportingHostCatalogSelection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


