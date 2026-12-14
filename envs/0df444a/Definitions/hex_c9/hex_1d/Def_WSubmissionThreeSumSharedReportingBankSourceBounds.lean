-- Prove2me | Definitions.hex_c9.hex_1d.Def_WSubmissionThreeSumSharedReportingBankSourceBounds
-- name    : WSubmissionThreeSumSharedReportingBankSourceBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:37:43.366499+00:00
-- url     : https://prove2.me/theorems/c91dc1d4-5b95-5a27-92d8-3c64508ba544
-- title:
--   W module Submission.ThreeSum.SharedReportingBankSourceBounds
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_05.hex_f6.Def_WSubmissionThreeSumSharedReportingBankSources
import Definitions.hex_37.hex_8b.Def_WSubmissionThreeSumSourceBandFinite
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Retained source pointers and complete source families precede the bank end -/

namespace ThreeSum.SharedReportingBankSources

open Light SubsetAddress BlockIndexedQuery GlobalEncoding

theorem source_bounds {base NB NC g h J cut i s : ℕ}
    (hi : i < SourceBandPairSlices.count NB NC g)
    (hs : s < LightBlockSourceCatalog.count h J) :
    leftCell base h J cut i s < SourceBandBankData.finish base NB NC g h J cut ∧
    rightCell base h J cut i s < SourceBandBankData.finish base NB NC g h J cut ∧
    leftBase base h J cut i s+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤
      SourceBandBankData.finish base NB NC g h J cut ∧
    rightBase base h J cut i s+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤
      SourceBandBankData.finish base NB NC g h J cut := by
  have hend := SourceBandBankLayout.baseAt_mono (SourceBandBankData.first base) h J cut
    (show i+1 ≤ SourceBandPairSlices.count NB NC g by omega)
  have hwork := (SourceBandBankLayout.work_le_end (SourceBandBankData.first base) h J cut i).trans hend
  change LightBlockSourceBatchLayout.work (bankBase base h J cut i)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut ≤
      SourceBandBankData.finish base NB NC g h J cut at hwork
  have hhead := LightBlockSourceBatchLayout.banks_le_work (bankBase base h J cut i)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut
  unfold LightBlockSourceBatchLayout.banks at hhead
  have hright := (LightBlockSourceBatchLayout.right_end_le_masks
    (base := bankBase base h J cut i) (W := J*(512*h)) (cut := cut) hs).trans
    (LightBlockSourceBatchLayout.masks_le_work _ _ _ _)
  have hleft := LightBlockSourceBatchLayout.right_ge_left (bankBase base h J cut i)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut s
  change leftBase base h J cut i s ≤ rightBase base h J cut i s at hleft
  change rightBase base h J cut i s+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤
    LightBlockSourceBatchLayout.work (bankBase base h J cut i)
      (LightBlockSourceCatalog.count h J) (J*(512*h)) cut at hright
  unfold leftCell rightCell
  omega

theorem source_card_le (n g i : ℕ) : (SourceBandPartition.source n g i).card ≤ g := by
  rw [SourceBandPartition.source_card]
  exact BandPartition.length_le n g i

theorem left_abs_le (p : ℤ) (NB g i h J s : ℕ) (fB : ℕ → ℤ)
    (S : Finset (Fin (J*(512*h)))) :
    |leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val)
      (BlockSourceOccurrenceOrder.representative h J s) S| ≤ (g : ℤ) :=
  (leftSource_abs_le _ _ _ _ _).trans (Int.ofNat_le.mpr (source_card_le NB g i))

theorem right_abs_le (p shift : ℤ) (NC g i h J s : ℕ) (fC : ℕ → ℤ)
    (S : Finset (Fin (J*(512*h)))) :
    |rightSource p shift (SourceBandPartition.source NC g i) (fun t : Fin NC => fC t.val)
      (BlockSourceOccurrenceOrder.representative h J s) S| ≤ (g : ℤ) :=
  (rightSource_abs_le _ _ _ _ _ _).trans (Int.ofNat_le.mpr (source_card_le NC g i))

end ThreeSum.SharedReportingBankSources
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


