-- Prove2me | Definitions.hex_d8.hex_4d.Def_WSubmissionThreeSumEncodedColorPrimeData
-- name    : WSubmissionThreeSumEncodedColorPrimeData
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:05:39.917028+00:00
-- url     : https://prove2.me/theorems/d84d8875-f7f3-579e-a9d7-8d9379c41dcb
-- title:
--   W module Submission.ThreeSum.EncodedColorPrimeData
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_ad.hex_75.Def_WSubmissionThreeSumLightBandPrimeDepth
import Definitions.hex_3a.hex_e4.Def_WSubmissionThreeSumLightBandPrimeConstruction
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Retained common-prime metadata for one actual color execution -/

namespace ThreeSum.EncodedColorPrimeData

open Light

def poolBase (free : ℕ) : ℕ := free+6
def prefixBase (free y : ℕ) : ℕ := poolBase free+3*y
def nextFree (free M y : ℕ) : ℕ := prefixBase free y+LightBandPrimeDepth.depth M y+1

def values (free M y p : ℕ) : List ℤ :=
  [p,LightBandPrimeDepth.depth M y,nextFree free M y,poolBase free,LightPrimePool.size y,prefixBase free y]

structure Stored (μ : ℕ → ℤ) (free M y : ℕ) (qs : ℕ → ℕ) : Prop where
  header : Seg μ free (values free M y (qs (LightBandPrimeDepth.depth M y)))
  pool : SegN μ (poolBase free) (LightPrimePool.values y)
  prefixes : ∀ i ≤ LightBandPrimeDepth.depth M y, μ (prefixBase free y+i)=(qs i : ℤ)

theorem Stored.heads_read {μ : ℕ → ℤ} {free M y : ℕ} {qs : ℕ → ℕ} (H : Stored μ free M y qs) :
    μ free=(qs (LightBandPrimeDepth.depth M y) : ℤ) ∧
    μ (free+1)=(LightBandPrimeDepth.depth M y : ℤ) ∧
    μ (free+2)=(nextFree free M y : ℤ) ∧
    μ (free+3)=(poolBase free : ℤ) ∧
    μ (free+4)=(LightPrimePool.size y : ℤ) ∧
    μ (free+5)=(prefixBase free y : ℤ) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [values] using H.header.getD (i := 0) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 1) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 2) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 3) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 4) (by simp [values]) 0
  · simpa [values] using H.header.getD (i := 5) (by simp [values]) 0

theorem Stored.of_kept {μ ν : ℕ → ℤ} {free M y bound : ℕ} {qs : ℕ → ℕ}
    (H : Stored μ free M y qs) (K : Kept μ ν bound) (hb : nextFree free M y ≤ bound) :
    Stored ν free M y qs := by
  have hs := LightPrimePool.size_le y
  have hb' : free+6+3*y+LightBandPrimeDepth.depth M y+1 ≤ bound := hb
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hi' : i < 6 := by simpa only [values,List.length_cons,List.length_nil] using hi
    exact (K _ (by omega)).trans (H.header i hi)
  · apply H.pool.congr
    intro i hi
    have hi' : i < LightPrimePool.size y := by simpa only [LightPrimePool.size,List.length_map] using hi
    exact K _ (by unfold poolBase; omega)
  · intro i hi
    exact (K _ (by unfold prefixBase poolBase; omega)).trans (H.prefixes i hi)

end ThreeSum.EncodedColorPrimeData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


