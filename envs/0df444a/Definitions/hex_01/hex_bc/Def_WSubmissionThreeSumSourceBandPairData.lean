-- Prove2me | Definitions.hex_01.hex_bc.Def_WSubmissionThreeSumSourceBandPairData
-- name    : WSubmissionThreeSumSourceBandPairData
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:15:16.707364+00:00
-- url     : https://prove2.me/theorems/01bc6823-9066-511e-b6f4-31afa7e6ac00
-- title:
--   W module Submission.ThreeSum.SourceBandPairData
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_85.hex_94.Def_WSubmissionThreeSumSourceBandData
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Two retained original-band catalogs and one shared empty histogram -/

namespace ThreeSum.SourceBandPairData

open Light BandPartition

def leftBase (base : ℕ) : ℕ := base+8
def rightBase (base NL g m : ℕ) : ℕ := SourceBandLayout.work (leftBase base) NL g m
def zeroBase (base NL NR g m : ℕ) : ℕ := SourceBandLayout.work (rightBase base NL g m) NR g m
def next (base NL NR g m : ℕ) : ℕ := zeroBase base NL NR g m+m+1

theorem work_ge (base n g m : ℕ) : base ≤ SourceBandLayout.work base n g m := by
  unfold SourceBandLayout.work SourceBandLayout.hist SourceBandLayout.data
  omega

theorem ordered (base NL NR g m : ℕ) :
    leftBase base ≤ rightBase base NL g m ∧
    rightBase base NL g m ≤ zeroBase base NL NR g m ∧
    zeroBase base NL NR g m < next base NL NR g m := by
  exact ⟨work_ge _ _ _ _,work_ge _ _ _ _,by unfold next; omega⟩

def header (base NL NR g m : ℕ) : List ℤ :=
  [leftBase base,size NL g,rightBase base NL g m,size NR g,
    zeroBase base NL NR g m,next base NL NR g m,NL,NR]

structure Data (μ : ℕ → ℤ) (fL fR : ℕ → ℤ) (base NL NR g p m : ℕ) (shift : ℤ) : Prop where
  left : ∀ i < size NL g, SourceBandData.At μ fL (leftBase base) NL g p m 0 i
  right : ∀ i < size NR g, SourceBandData.At μ fR (rightBase base NL g m) NR g p m shift i
  zero : ∀ r ≤ m, μ (zeroBase base NL NR g m+r)=0

structure Stored (μ : ℕ → ℤ) (fL fR : ℕ → ℤ) (base NL NR g p m : ℕ) (shift : ℤ)
    extends Data μ fL fR base NL NR g p m shift : Prop where
  heads : Seg μ base (header base NL NR g m)

theorem Data.transfer {μ ν : ℕ → ℤ} {fL fR : ℕ → ℤ} {base NL NR g p m : ℕ} {shift : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (hm : 0 < m)
    (K : ∀ a, leftBase base ≤ a → ν a=μ a) : Data ν fL fR base NL NR g p m shift := by
  have ho := ordered base NL NR g m
  refine ⟨?_,?_,?_⟩
  · intro i hi
    apply (H.left i hi).transfer hm
    · intro q _
      exact K _ (by omega)
    · intro a ha _
      have hb := SourceBandLayout.data_le_hist (leftBase base) NL g m i
      unfold SourceBandLayout.data at hb
      exact K _ (by omega)
  · intro i hi
    apply (H.right i hi).transfer hm
    · intro q _
      exact K _ (by omega)
    · intro a ha _
      have hb := SourceBandLayout.data_le_hist (rightBase base NL g m) NR g m i
      unfold SourceBandLayout.data at hb
      exact K _ (by omega)
  · intro r hr
    exact (K _ (by omega)).trans (H.zero r hr)

theorem Stored.of_kept {μ ν : ℕ → ℤ} {fL fR : ℕ → ℤ}
    {base NL NR g p m bound : ℕ} {shift : ℤ}
    (H : Stored μ fL fR base NL NR g p m shift) (hm : 0 < m)
    (K : Kept μ ν bound) (hb : next base NL NR g m ≤ bound) :
    Stored ν fL fR base NL NR g p m shift := by
  have ho := ordered base NL NR g m
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    exact (H.left i hi).of_kept hm hi K (by change rightBase base NL g m ≤ bound; omega)
  · intro i hi
    exact (H.right i hi).of_kept hm hi K (by change zeroBase base NL NR g m ≤ bound; omega)
  · intro r hr
    exact (K _ (by unfold next at hb; omega)).trans (H.zero r hr)
  · intro i hi
    have hi' : i < 8 := by simpa only [header,List.length_cons,List.length_nil] using hi
    exact (K _ (by unfold leftBase at ho; omega)).trans (H.heads i hi)

theorem Data.empty_buckets {μ : ℕ → ℤ} {fL fR : ℕ → ℤ}
    {base NL NR g p m : ℕ} {shift : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (key : ℕ → ℕ) :
    SourceBuckets.Stored μ key 0 m (zeroBase base NL NR g m) (next base NL NR g m) := by
  refine ⟨?_,?_⟩
  · intro r hr
    simpa only [SourceBuckets.offset,LightHistogram.count_zero,Finset.sum_const_zero,Nat.cast_zero]
      using H.zero r hr
  · intro i hi
    omega

theorem Data.empty_histogram {μ : ℕ → ℤ} {fL fR v : ℕ → ℤ}
    {base NL NR g p m : ℕ} {shift d : ℤ}
    (H : Data μ fL fR base NL NR g p m shift) (r : ℕ) (hr : r < m) :
    μ (zeroBase base NL NR g m+r)=
      (LightBlockSourceRetainedStages.histogram p m d v 0 r : ℤ) := by
  simpa only [LightBlockSourceRetainedStages.histogram,LightHistogram.count_zero,Nat.cast_zero]
    using H.zero r hr.le

end ThreeSum.SourceBandPairData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


