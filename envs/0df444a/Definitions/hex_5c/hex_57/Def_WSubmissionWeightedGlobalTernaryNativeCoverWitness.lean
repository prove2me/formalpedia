-- Prove2me | Definitions.hex_5c.hex_57.Def_WSubmissionWeightedGlobalTernaryNativeCoverWitness
-- name    : WSubmissionWeightedGlobalTernaryNativeCoverWitness
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:24:09.044851+00:00
-- url     : https://prove2.me/theorems/5c573803-bbea-51b2-a267-80a4957223d3
-- title:
--   W module Submission.Weighted.Global.TernaryNativeCoverWitness
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_7e.hex_cc.Def_WSubmissionWeightedGlobalTernaryOversizePrime
import Definitions.hex_08.hex_45.Def_WSubmissionThreeSumTernaryCanonicalDictionaries
import Definitions.hex_f7.hex_74.Def_WSubmissionThreeSumTernaryOriginalKeyCodes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalNativeCoverWitness
open Finset TernaryJointType TernaryCoverLocal WeightedGlobalLocalParameters
open WeightedGlobalCoverGoodMaps WeightedGlobalCoverFrequency TernaryFixedDictionaries
open TernaryCanonicalDictionaries
variable {m p : ℕ} [Fact p.Prime]
variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 3000000

theorem retained_edge {B τ : ℕ}
    (w : Weight m p) (a b : ZMod p) (hc : Covers m p B τ w (a,b)) :
    w∉rawBadMaps m p τ ∧ ∃ e : ActualEdge m,
      leftHash w e=a ∧ rightHash w e=b ∧
      TernaryCoverTrimming.bucketSize (fieldVertices (fixedLength m) p (fixedAlpha m))
        TernaryCoverHashes.leftVector w a≤B ∧
      TernaryCoverTrimming.bucketSize (fieldVertices (fixedLength m) p (fixedAlpha m))
        TernaryCoverHashes.rightVector w b≤B := by
  classical
  have hg : w∉rawBadMaps m p τ := by
    intro hw
    simpa [Covers,prunedHit,hw] using hc
  have hh : hitCount (fixedAlpha m) (fixedPi m) B w a b≠0 := by
    simpa only [Covers,prunedHit,if_neg hg] using hc
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
  have ht := (mem_filter.mp he).2
  change w∈TernaryCoverTrimming.trimmedPairEvent _ _ a b _ _ B at ht
  obtain ⟨hpair,hcaps⟩ := mem_filter.mp ht
  have hhash := (mem_filter.mp hpair).2
  exact ⟨hg,e,hhash.1,hhash.2,hcaps⟩

def leftRecord (i : I) (e : ActualEdge m) : SourceRecord (fixedLength m) (fixedAlpha m) I :=
  (i,⟨left e,left_mem_vertices e⟩)
def rightRecord (i : I) (e : ActualEdge m) : SourceRecord (fixedLength m) (fixedAlpha m) I :=
  (i,⟨right e,right_mem_vertices e⟩)

theorem local_record_witness (maps : I → Weight m p) (B τ : ℕ)
    (hcover : ∀ a b : ZMod p, ∃ i, Covers m p B τ (maps i) (a,b)) (a b : ZMod p) :
    ∃ i : I, ∃ e : ActualEdge m,
      maps i∉rawBadMaps m p τ ∧
      leftRecord i e∈records false maps B ∧ rightRecord i e∈records true maps B ∧
      leftNative maps (leftRecord i e)=a ∧ rightNative maps (rightRecord i e)=b ∧
      outputHash (maps i) (output e)=a+b := by
  classical
  obtain ⟨i,hi⟩ := hcover a b
  obtain ⟨hg,e,hl,hr,hbl,hbr⟩ := retained_edge (maps i) a b hi
  have hln : leftNative maps (leftRecord i e)=a := hl
  have hrn : rightNative maps (rightRecord i e)=b := hr
  refine ⟨i,e,hg,?_,?_,hln,hrn,?_⟩
  · have ha : acceptedLeft maps B (leftRecord i e) := by
      unfold acceptedLeft
      change TernaryCoverTrimming.bucketSize _ _ (maps i) (leftNative maps (leftRecord i e))≤B
      rw [hln]
      exact hbl
    simpa [records,trimmedLeftRecords] using ha
  · have ha : acceptedRight maps B (rightRecord i e) := by
      unfold acceptedRight
      change TernaryCoverTrimming.bucketSize _ _ (maps i) (rightNative maps (rightRecord i e))≤B
      rw [hrn]
      exact hbr
    simpa [records,trimmedRightRecords] using ha
  · rw [← hashes_add,hl,hr]

/-- A full native-coordinate vector has one retained local choice in every
coordinate. The list retains map occurrences, source words, and output type. -/
theorem vector_record_witness (maps : I → Weight m p) (B τ : ℕ)
    (hcover : ∀ a b : ZMod p, ∃ i, Covers m p B τ (maps i) (a,b))
    {r : ℕ} (a b : Fin r → ZMod p) :
    ∃ occurrence : Fin r → I, ∃ edge : Fin r → ActualEdge m,
      ∀ j, maps (occurrence j)∉rawBadMaps m p τ ∧
        leftRecord (occurrence j) (edge j)∈records false maps B ∧
        rightRecord (occurrence j) (edge j)∈records true maps B ∧
        leftNative maps (leftRecord (occurrence j) (edge j))=a j ∧
        rightNative maps (rightRecord (occurrence j) (edge j))=b j ∧
        outputHash (maps (occurrence j)) (output (edge j))=a j+b j := by
  classical
  have hh (j : Fin r) := local_record_witness maps B τ hcover (a j) (b j)
  choose occurrence edge he using hh
  exact ⟨occurrence,edge,he⟩


theorem source_records_nonempty (maps : I → Weight m p) (B τ : ℕ)
    (hcover : ∀ a b : ZMod p, ∃ i, Covers m p B τ (maps i) (a,b)) :
    0<(records (α := fixedAlpha m) false maps B).length ∧
      0<(records (α := fixedAlpha m) true maps B).length := by
  obtain ⟨i,e,hg,hl,hr,hlh,hrh,hout⟩ := local_record_witness maps B τ hcover 0 0
  constructor
  · by_contra hn
    have hz : records (α := fixedAlpha m) false maps B=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [hz] using hl
  · by_contra hn
    have hz : records (α := fixedAlpha m) true maps B=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [hz] using hr

open WeightedGlobalOversizePrime

def nativeMaps (K m k : ℕ) (i : Fin (nativeFamily K m k).length) :
    Weight m (nativePrime K m) := (nativeFamily K m k)[i.val]

theorem nativeMaps_cover {K m k : ℕ} (hK : 0<K) (hm : 0<m) (hk : 0<k)
    (a b : ZMod (nativePrime K m)) :
    ∃ i : Fin (nativeFamily K m k).length,
      Covers m (nativePrime K m) (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m))
        (WeightedGlobalCoverCapParameters.rawThreshold (nativePrime K m)
          (WeightedGlobalCoverCapParameters.sourceCap m (nativePrime K m)) k)
        (nativeMaps K m k i) (a,b) := by
  obtain ⟨w,hw,hc⟩ := native_family_covers hK hm hk (a,b)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  refine ⟨i,?_⟩
  have he : nativeMaps K m k i=w := by simpa only [nativeMaps,List.get_eq_getElem] using hi
  rw [he]
  exact hc

end ThreeSum.WeightedGlobalNativeCoverWitness
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


