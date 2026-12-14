-- Prove2me | Definitions.hex_f2.hex_1e.Def_WSubmissionThreeSumLightBlockSourceRetainedStages
-- name    : WSubmissionThreeSumLightBlockSourceRetainedStages
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:56:52.65883+00:00
-- url     : https://prove2.me/theorems/f21e133b-6f1a-5df4-97b1-8608f90f5da8
-- title:
--   W module Submission.ThreeSum.LightBlockSourceRetainedStages
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_eb.hex_47.Def_WSubmissionThreeSumLightSourceRetainedStages
import Definitions.hex_e2.hex_df.Def_WSubmissionThreeSumLightBlockSourceStages
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact block source stages using the shared original-input histograms

The histogram read condition is the ordinary output of the already costed
`LightSourceHistogram` program. The physical array-index equivalence supplies
its semantic connection to the finite original input set. Once retained, this
same histogram supports every occurrence vector of the corresponding band.
-/

namespace ThreeSum.LightBlockSourceRetainedStages

open Light BlockEncoding BlockIndex BlockSourceEncoding GlobalEncoding
open SubsetAddress LightBlockSourceBuild

set_option maxHeartbeats 1800000

def histogram (p m : ℕ) (shift : ℤ) (v : ℕ → ℤ) (N r : ℕ) : ℕ :=
  LightHistogram.count (fun j => LightSourceResidues.key p m shift (v j)) r N

theorem histogram_le (p m : ℕ) (shift : ℤ) (v : ℕ → ℤ) (N r : ℕ) :
    histogram p m shift v N r ≤ N := LightHistogram.count_le ..

theorem source_eq_left {β : Type*} [Fintype β] [DecidableEq β]
    {h J N : ℕ} (p : ℕ) (B : Finset β) (b : β → ℤ)
    (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hinput : ∀ i : Fin N, v i.val = b (e i)) :
    LightSourceRetainedStages.source (modulus h J)
      (fun S => endpointLeft (outputOccurrences q) (unindexSet S))
      (fun S => if LeftAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
      (histogram p (modulus h J) 0 v N) = BlockIndexedQuery.leftSource (p : ℤ) B b q := by
  funext S
  exact congrArg (fun n : ℕ => (n : ℤ))
    (left_value (outputOccurrences q) p B b (fun _ => unindexSet S) v e hinput 0)

theorem source_eq_right {β : Type*} [Fintype β] [DecidableEq β]
    {h J N : ℕ} (p : ℕ) (shift : ℤ) (B : Finset β) (b : β → ℤ)
    (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hinput : ∀ i : Fin N, v i.val = b (e i)) :
    LightSourceRetainedStages.source (modulus h J)
      (fun S => endpointRight (outputOccurrences q) (unindexSet S))
      (fun S => if RightAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
      (histogram p (modulus h J) shift v N) =
      BlockIndexedQuery.rightSource (p : ℤ) shift B b q := by
  funext S
  exact congrArg (fun n : ℕ => (n : ℤ))
    (right_value (outputOccurrences q) p shift B b (fun _ => unindexSet S) v e hinput 0)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets_left {β : Type*} [Fintype β] [DecidableEq β] {pMain : ℕ}
    (C : LightSourceRetainedStages.Procs P pMain)
    {μ : ℕ → ℤ} {h J N raw flags p table base work cut maskBase : ℕ}
    (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+8 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h))
    (hraw : raw+downsetCap (J*(512*h)) cut ≤ base)
    (hflags : flags+downsetCap (J*(512*h)) cut ≤ base)
    (htable : table+modulus h J ≤ base)
    (hdata : base+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ maskBase)
    (hmasks : maskBase+downsetCap (J*(512*h)) cut ≤ work)
    (hspace : LightSourceRetainedStages.space work (J*(512*h)) (endpointBound h J) ≤ lim.space)
    (hword : (LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) N : ℤ) ≤ lim.word)
    (hinput : ∀ i : Fin N, v i.val = b (e i))
    (hhistRead : ∀ r < modulus h J, μ (table+r) = (histogram p (modulus h J) 0 v N r : ℤ))
    (hrawRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (raw+i) = endpointLeft (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i))
    (hflagRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (flags+i) = (if LeftAllowed (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i)
        then 1 else 0 : ℕ)) :
    Meets lim P pMain d
      [raw,flags,table,base,modulus h J,work,J*(512*h),cut,maskBase,downsetCap (J*(512*h)) cut]
      μ (LightSourceRetainedStages.time (J*(512*h)) cut (endpointBound h J))
      (fun _ ν => LightZetaStages.StoredThrough ν base cut
        (BlockIndexedQuery.leftSource (p : ℤ) B b q) (J*(512*h)) ∧ Kept μ ν base) := by
  have run := C.meets (d := d) (μ := μ) (raw := raw) (flags := flags)
    (table := table) (base := base) (m := modulus h J) (work := work)
    (L := J*(512*h)) (cut := cut) (maskBase := maskBase) (E := endpointBound h J) (B := N)
    (fun S => endpointLeft (outputOccurrences q) (unindexSet S))
    (fun S => if LeftAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
    (histogram p (modulus h J) 0 v N)
    hw hd (modulus_pos h J) hcut hraw hflags htable hdata hmasks hspace hword hrawRead
    (fun S _ => endpointLeft_abs_le (outputOccurrences q) (unindexSet S)) hflagRead
    (fun S _ => by split <;> omega) hhistRead (fun r _ => histogram_le ..)
  rw [source_eq_left p B b q v e hinput] at run
  exact run

theorem meets_right {β : Type*} [Fintype β] [DecidableEq β] {pMain : ℕ}
    (C : LightSourceRetainedStages.Procs P pMain)
    {μ : ℕ → ℤ} {h J N raw flags p table base work cut maskBase : ℕ} {shift : ℤ}
    (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+8 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h))
    (hraw : raw+downsetCap (J*(512*h)) cut ≤ base)
    (hflags : flags+downsetCap (J*(512*h)) cut ≤ base)
    (htable : table+modulus h J ≤ base)
    (hdata : base+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ maskBase)
    (hmasks : maskBase+downsetCap (J*(512*h)) cut ≤ work)
    (hspace : LightSourceRetainedStages.space work (J*(512*h)) (endpointBound h J) ≤ lim.space)
    (hword : (LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) N : ℤ) ≤ lim.word)
    (hinput : ∀ i : Fin N, v i.val = b (e i))
    (hhistRead : ∀ r < modulus h J, μ (table+r) = (histogram p (modulus h J) shift v N r : ℤ))
    (hrawRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (raw+i) = endpointRight (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i))
    (hflagRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (flags+i) = (if RightAllowed (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i)
        then 1 else 0 : ℕ)) :
    Meets lim P pMain d
      [raw,flags,table,base,modulus h J,work,J*(512*h),cut,maskBase,downsetCap (J*(512*h)) cut]
      μ (LightSourceRetainedStages.time (J*(512*h)) cut (endpointBound h J))
      (fun _ ν => LightZetaStages.StoredThrough ν base cut
        (BlockIndexedQuery.rightSource (p : ℤ) shift B b q) (J*(512*h)) ∧ Kept μ ν base) := by
  have run := C.meets (d := d) (μ := μ) (raw := raw) (flags := flags)
    (table := table) (base := base) (m := modulus h J) (work := work)
    (L := J*(512*h)) (cut := cut) (maskBase := maskBase) (E := endpointBound h J) (B := N)
    (fun S => endpointRight (outputOccurrences q) (unindexSet S))
    (fun S => if RightAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
    (histogram p (modulus h J) shift v N)
    hw hd (modulus_pos h J) hcut hraw hflags htable hdata hmasks hspace hword hrawRead
    (fun S _ => endpointRight_abs_le (outputOccurrences q) (unindexSet S)) hflagRead
    (fun S _ => by split <;> omega) hhistRead (fun r _ => histogram_le ..)
  rw [source_eq_right p shift B b q v e hinput] at run
  exact run

end ThreeSum.LightBlockSourceRetainedStages
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


