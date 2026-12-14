-- Prove2me | Definitions.hex_d6.hex_54.Def_WSubmissionThreeSumLightTernarySourceHostBudget
-- name    : WSubmissionThreeSumLightTernarySourceHostBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:30:23.89047+00:00
-- url     : https://prove2.me/theorems/d654d152-4cea-578d-8103-0d81b40087a5
-- title:
--   W module Submission.ThreeSum.LightTernarySourceHostBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7a.hex_47.Def_WSubmissionThreeSumLightTernarySourceHost
import Definitions.hex_98.hex_b7.Def_WSubmissionThreeSumLightTernaryParallelBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
namespace ThreeSum.LightTernarySourceHostBudget
open LightTernarySourceHost

/-- The source host pays for all three product dictionaries, all emitted
original-position matches, and every map-separated compact bank cell. -/
theorem time_bound (xs ys zs : List ℤ) (hxy : ys.length=xs.length) (hxz : zs.length=xs.length)
    (hm : 1≤xs.length) (p J M NL U L bank groups cap : ℕ) (input : ℕ → ℤ)
    (hcap : ∀ i<NL, LightHistogram.count
      (fun j => WantedResidueKeys.code M 0 (dictionary xs p J j))
      (WantedResidueKeys.code M 0 (input i)) (size xs J)≤cap) :
    time xs ys zs p J M NL U L bank groups input ≤
      4000*(J+1)*(size xs J+xs.length+1)+
      2000*(NL+size xs J+M+NL*cap+1)*(Nat.log 2 (U+1)+Nat.log 2 (M+1)+1)+
      1000*(L+1)*(NL*cap+groups*bank+1)+500 := by
  have hhcap : ∀ i<NL, LightHistogram.count
      (fun j => WantedResidueKeys.code M 0 ((LightTernaryOriginalJoin.keys (p : ℤ) xs J).getD j 0))
      (WantedResidueKeys.code M 0 (input i)) (LightTernaryOriginalJoin.keys (p : ℤ) xs J).length≤cap := by
    simpa only [LightTernaryOriginalJoin.keys,RadixKeyLists.values_length,dictionary,size] using hcap
  have hc := LightTernaryOriginalJoin.joinCount_le_of_cap hhcap
  have hc' : count xs p J M NL input≤NL*cap := by
    change WantedResidueKeys.total M input (fun j => (RadixKeyLists.values (p : ℤ) xs J).getD j 0)
      NL (xs.length^J) 0≤NL*cap
    simpa only [LightTernaryOriginalJoin.joinCount,LightTernaryOriginalJoin.keys,
      RadixKeyLists.values_length] using hc
  have hinit := LightTernaryParallelBudget.parallel_time_bound xs ys zs hxy hxz hm J
  have hjoin := LightTernaryOriginalJoin.time_bound_of_cap (U := U) (D := 0) hhcap
  have hjoin' : LightWantedSetup.time M input (dictionary xs p J) NL (size xs J) U 0 0≤
      2000*(NL+size xs J+M+NL*cap+1)*(Nat.log 2 (U+1)+Nat.log 2 (M+1)+1) := by
    change LightWantedSetup.time M input (fun j => (RadixKeyLists.values (p : ℤ) xs J).getD j 0)
      NL (xs.length^J) U 0 0≤_
    simpa only [LightTernaryOriginalJoin.keys,RadixKeyLists.values_length,size,Nat.add_zero] using hjoin
  have hhist := LightTernaryGroupedSources.time_bound L (count xs p J M NL input) bank groups
  have hhist' : LightTernaryGroupedSources.time L (count xs p J M NL input) bank groups≤
      1000*(L+1)*(NL*cap+groups*bank+1) := hhist.trans (Nat.mul_le_mul_left _ (by omega))
  unfold time
  change _≤4000*(J+1)*(xs.length^J+xs.length+1)+_+_+500
  omega
end ThreeSum.LightTernarySourceHostBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


