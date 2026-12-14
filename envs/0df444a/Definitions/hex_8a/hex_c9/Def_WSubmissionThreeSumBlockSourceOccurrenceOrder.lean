-- Prove2me | Definitions.hex_8a.hex_c9.Def_WSubmissionThreeSumBlockSourceOccurrenceOrder
-- name    : WSubmissionThreeSumBlockSourceOccurrenceOrder
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:11:07.150847+00:00
-- url     : https://prove2.me/theorems/8ac9ff13-a4bb-5867-9eb9-65d77f6406d0
-- title:
--   W module Submission.ThreeSum.BlockSourceOccurrenceOrder
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c2.hex_3a.Def_WSubmissionThreeSumOutputDecodeOccurrenceCode
import Definitions.hex_74.hex_c1.Def_WSubmissionThreeSumBlockSourceSharing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact source-bank order and reuse by decoded global outputs

A source-bank row is the big-endian radix expansion of its physical index.
Its representative carries a fixed legal output subset solely to reuse the
original source definitions. No output-subset choice enters the stored row
or the source function. The actual global-output decoder supplies exactly
the bank index needed by a query.
-/

namespace ThreeSum.BlockSourceOccurrenceOrder

open GlobalEncoding BlockEncoding BlockCoefficientRows OutputDecodeOrder
open OutputDecodeRecords OutputDecodeOccurrenceCode GlobalKeyEnumeration

def occurrences (h J k : ℕ) : Occurrences h J := fun j =>
  ⟨(indices (scheduleSize h) J k).getD j.val 0,indices_getD_lt (schedule_pos h) j.isLt⟩

def representative (h J k : ℕ) : GlobalOutput h J :=
  fun j => (occurrences h J k j,(blockDefault h).2)

@[simp] theorem outputOccurrences_representative (h J k : ℕ) :
    outputOccurrences (representative h J k) = occurrences h J k := rfl

theorem row_coordinate {h J k j : ℕ} (hj : j < J) :
    occurrenceIndices (outputOccurrences (representative h J k)) j =
      (indices (scheduleSize h) J k).getD j 0 := by
  rw [occurrenceIndices_fin _ ⟨j,hj⟩]
  rfl

theorem decoded_occurrences {h J k : ℕ} (hk : k < localCount h^J) :
    outputOccurrences (representative h J (code (scheduleSize h) (layerCount h) J k)) =
      outputOccurrences ((globalRecords h J).getD k (outputDefault h J)) := by
  funext j
  apply Fin.ext
  change (indices (scheduleSize h) J (code (scheduleSize h) (layerCount h) J k)).getD j.val 0 = _
  rw [source_code_coordinate h J k j.isLt]
  exact (original_occurrence_index hk j).symm

theorem leftSource_decoded {β : Type*} [Fintype β] [DecidableEq β]
    {h J k : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ) (hk : k < localCount h^J) :
    BlockIndexedQuery.leftSource P B b
      (representative h J (code (scheduleSize h) (layerCount h) J k)) =
    BlockIndexedQuery.leftSource P B b ((globalRecords h J).getD k (outputDefault h J)) :=
  BlockSourceSharing.leftSource_eq_of_occurrences P B b (decoded_occurrences hk)

theorem rightSource_decoded {β : Type*} [Fintype β] [DecidableEq β]
    {h J k : ℕ} (P d : ℤ) (B : Finset β) (b : β → ℤ) (hk : k < localCount h^J) :
    BlockIndexedQuery.rightSource P d B b
      (representative h J (code (scheduleSize h) (layerCount h) J k)) =
    BlockIndexedQuery.rightSource P d B b ((globalRecords h J).getD k (outputDefault h J)) :=
  BlockSourceSharing.rightSource_eq_of_occurrences P d B b (decoded_occurrences hk)

end ThreeSum.BlockSourceOccurrenceOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


