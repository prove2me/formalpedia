-- Prove2me | Definitions.hex_24.hex_f7.Def_WSubmissionThreeSumLightOriginalSurvivorStage
-- name    : WSubmissionThreeSumLightOriginalSurvivorStage
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:33:45.643606+00:00
-- url     : https://prove2.me/theorems/24f76bda-a360-5a99-9e5e-80524b00022c
-- title:
--   W module Submission.ThreeSum.LightOriginalSurvivorStage
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_43.hex_6a.Def_WSubmissionThreeSumLightOriginalSurvivors
import Definitions.hex_da.hex_0c.Def_WSubmissionThreeSumLightReportingGather
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_21.hex_5c.Def_WSubmissionThreeSumLightOriginalBucketFilter
import Definitions.hex_6d.hex_31.Def_WSubmissionThreeSumLightOriginalCollisionCleanup
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual exact cleanup followed by aligned compact original values and keys. -/
noncomputable section
namespace ThreeSum.LightOriginalSurvivorStage
open Light ThreeSum.LightSubsetAddress ThreeSum.LightOriginalBucketFilter
open ThreeSum.LightOriginalCollisionCleanup ThreeSum.LightOriginalSurvivors
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def body : Stmt :=
  .call 1 [v 0,v 1,v 2,v 3,v 4] 17 ;;
  .call 2 [v 4 +' v 1,v 17,v 5,v 1,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 16 ;;
  .set 18 (v 1 -' v 17) ;;
  .call 6 [v 4,v 5,v 13,v 18,v 1] 19 ;;
  .call 6 [v 4,v 0,v 14,v 18,v 1] 19 ;;
  .store (v 15) (v 18) ;;
  .set 0 (v 16)

def program : Program := LightOriginalCollisionCleanup.program ++ [LightReportingGather.body,body]
def time (keys : ℕ → ℕ) (n scanN L : ℕ) : ℕ :=
  LightOriginalCollisionCleanup.time keys n scanN L +
    2*LightReportingGather.time (indices keys n).length + 300

def Above (μ ν : ℕ → ℤ) (boundary : ℕ) : Prop := ∀ x, boundary < x → ν x = μ x

def Unwritten (out n dstValues dstKeys count lengthCell x : ℕ) : Prop :=
  (x < out ∨ out+2*n ≤ x) ∧ (x < dstValues ∨ dstValues+count ≤ x) ∧
    (x < dstKeys ∨ dstKeys+count ≤ x) ∧ x ≠ lengthCell

def Preserves (μ ν : ℕ → ℤ) (out n dstValues dstKeys count lengthCell : ℕ) : Prop :=
  ∀ x, Unwritten out n dstValues dstKeys count lengthCell x → ν x = μ x

variable {lim : Limits}

theorem program_meets {keyBase n hist q out valuesBase scanBase scanN targetBase targetN powers W L U d
    dstValues dstKeys lengthCell : ℕ} (sign : ℤ)
    (μ : ℕ → ℤ) (keys : ℕ → ℕ) (values scan target : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hkeysSpace : keyBase+n ≤ out) (hhistSpace : hist+q ≤ out)
    (hvaluesSpace : valuesBase+n ≤ out) (hscanSpace : scanBase+scanN ≤ out)
    (htargetSpace : targetBase+targetN ≤ out) (hspace : powers+(W+1) ≤ out)
    (hfirst : out+2*n ≤ dstValues) (hsecond : dstValues+n ≤ dstKeys)
    (hthird : dstKeys+n ≤ lengthCell) (hlast : lengthCell+1 ≤ lim.space)
    (hword : ((targetN+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hkeys : ∀ i < n, keys i < q) (hreadKeys : ∀ i < n, μ (keyBase+i) = (keys i : ℤ))
    (hcounts : ∀ k < q, μ (hist+k) = (counts keys n k : ℤ))
    (hvalues : ∀ i < n, |values i| ≤ U) (hreadValues : ∀ i < n, μ (valuesBase+i) = values i)
    (hscan : ∀ i < scanN, |scan i| ≤ U) (hreadScan : ∀ i < scanN, μ (scanBase+i) = scan i)
    (hreadTarget : ∀ i < targetN, μ (targetBase+i) = target i)
    (hsign : |sign| ≤ 1) (hvalueWord : 2*(U : ℤ)+3 ≤ lim.word)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i < j → j < targetN → target i < target j)
    (hL : L ≤ W) (htargetN : targetN < 2^L) (hd : d+L+4 ≤ lim.depth) :
    Meets lim program 7 d
      [keyBase,n,hist,q,out,valuesBase,scanBase,scanN,targetBase,targetN,powers,L,sign,dstValues,dstKeys,lengthCell]
      μ (time keys n scanN L)
      (fun ret ν =>
        ret = (LightDeletedTwoSum.flag (badIndex keys n) values scan target targetN scanN
          (badIndices keys n).length sign : ℤ) ∧
        ν lengthCell = ((indices keys n).length : ℤ) ∧
        Seg ν out (cells (indices keys n)) ∧
        (∀ i < (indices keys n).length, ν (dstValues+i) = values (index keys n i)) ∧
        (∀ i < (indices keys n).length, ν (dstKeys+i) = (keys (index keys n i) : ℤ)) ∧
        Kept μ ν out ∧ Above μ ν lengthCell ∧
          Preserves μ ν out n dstValues dstKeys (indices keys n).length lengthCell) := by
  have ht := length_le keys n
  have hb := (lengths keys (counts keys n) n).2
  have hpartition := partition_lengths keys (counts keys n) n
  have hpart : (indices keys n).length + (badIndices keys n).length = n := hpartition
  have hnword : (n : ℤ) ≤ lim.word := by omega
  have hcword : ∀ k < q, (counts keys n k : ℤ) ≤ lim.word := by
    intro k hk
    exact (Int.ofNat_le.mpr (LightHistogram.count_le keys k n)).trans hnword
  have hf := LightOriginalBucketFilter.meets (P := program) (d := d+1)
    (pMain := 1) (by rfl) μ keys (counts keys n) hw
    hkeysSpace hhistSpace (by omega) hkeys hreadKeys hcounts hcword (by omega)
  apply Meets.of_body (p := 7) (by rfl : program[7]? = some body)
  unfold body time LightOriginalCollisionCleanup.time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hf _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hf) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> omega)
    on_goal -1 => (rintro badN ν ⟨hBadN,hGood,hBad,H⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  change badN = ((badIndices keys n).length : ℤ) at hBadN
  have hKeep {x : ℕ} (hx : x < out) : ν x = μ x := H x (Or.inl hx)
  have hIdRead : ∀ i < (badIndices keys n).length, ν (out+n+i) = (badIndex keys n i : ℤ) := by
    intro i hi
    have hh := hBad i (by simpa [cells,badIndices] using hi)
    rw [badIndex,dif_pos hi]
    simpa [cells,List.bind_eq_flatMap,List.pure_def,←List.map_eq_flatMap,List.getElem_map,badIndices] using hh
  have hPowers : Powers ν powers W := by
    intro i hi
    rw [hKeep (by omega),hpowers i hi]
  have hc := LightDeletedTwoSum.meets (P := program) (d := d+1) (badBase := out+n)
    (badN := (badIndices keys n).length) (valuesBase := valuesBase) (originalN := n)
    (scanBase := scanBase) (scanN := scanN) (targetBase := targetBase) (targetN := targetN)
    (powers := powers) (W := W) (L := L) (U := U) sign
    (pMain := 2) (pTwoSum := 3) (pLookup := 4) (pSearch := 5) rfl rfl rfl rfl ν
    (badIndex keys n) values scan target hw (by omega)
    (by omega) (by omega) (by omega) (by omega) hword (fun i hi => badIndex_lt hi) hIdRead
    hvalues (fun i hi => by rw [hKeep (by omega),hreadValues i hi]) hscan
    (fun i hi => by rw [hKeep (by omega),hreadScan i hi])
    (fun i hi => by rw [hKeep (by omega),hreadTarget i hi]) hsign hvalueWord hPowers hsorted hL htargetN (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hBadN,LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hBadN,LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hBadN,LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> omega)
    on_goal -1 => (rintro result ξ ⟨hResult,hMem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ξ
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen ((indices keys n).length : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hBadN,Int.natCast_add] <;> first | omega | (ring_nf; omega)) | omega | (simp [hBadN,Int.natCast_add] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hBadN,Int.natCast_add] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hGoodRead : ∀ i < (indices keys n).length, ν (out+i) = (index keys n i : ℤ) := by
    intro i hi
    have hh := hGood i (by simpa [cells,indices] using hi)
    rw [index,dif_pos hi]
    simpa [cells,indices,List.bind_eq_flatMap,List.pure_def,←List.map_eq_flatMap,List.getElem_map] using hh
  have hv := LightReportingGather.meets (P := program) (p := 6) (d := d+1)
    (indices := out) (src := valuesBase) (dst := dstValues) (t := (indices keys n).length)
    (n := n) rfl (index keys n) values hw (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (fun i hi => index_lt hi) hGoodRead
    (fun i hi => by rw [hKeep (by omega),hreadValues i hi])
    (fun i hi => (hvalues i hi).trans (by omega))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hv _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hv) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> omega)
    on_goal -1 => (rintro ignored ξ ⟨hValues,Hv⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hGoodRead' : ∀ i < (indices keys n).length, ξ (out+i) = (index keys n i : ℤ) := by
    intro i hi
    exact (Hv _ (Or.inl (by omega))).trans (hGoodRead i hi)
  have hk := LightReportingGather.meets (P := program) (p := 6) (d := d+1)
    (indices := out) (src := keyBase) (dst := dstKeys) (t := (indices keys n).length)
    (n := n) rfl (index keys n) (fun i => (keys i : ℤ)) hw (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (fun i hi => index_lt hi) hGoodRead'
    (fun i hi => by rw [Hv _ (Or.inl (by omega)),hKeep (by omega),hreadKeys i hi])
    (fun i hi => by rw [abs_of_nonneg (Int.natCast_nonneg _)]; have hh := hkeys i hi; omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hk _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hk) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightOriginalBucketFilter.time,LightDeletedTwoSum.time,LightReportingGather.time] <;> omega)
    on_goal -1 => (rintro ignored₂ ζ ⟨hKeys,Hk⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (lengthCell) ((indices keys n).length : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (result) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hResult] <;> first | omega | (ring_nf; omega)) | omega | (simp [hResult] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hResult] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using hResult
  · simp
  · intro i hi
    have hi' : i < (indices keys n).length := by simpa [cells] using hi
    simpa [indices] using (show (Function.update ζ lengthCell ((indices keys n).length : ℤ)) (out+i) =
        (cells (indices keys n))[i] from by
      rw [Function.update_of_ne (by omega),Hk _ (Or.inl (by omega)),Hv _ (Or.inl (by omega))]
      exact hGood i hi)
  · intro i hi
    change (Function.update ζ lengthCell ((indices keys n).length : ℤ)) (dstValues+i) = _
    rw [Function.update_of_ne (by omega),Hk _ (Or.inl (by omega))]
    exact hValues i hi
  · intro i hi
    change (Function.update ζ lengthCell ((indices keys n).length : ℤ)) (dstKeys+i) = _
    rw [Function.update_of_ne (by omega)]
    exact hKeys i hi
  · intro x hx
    change (Function.update ζ lengthCell ((indices keys n).length : ℤ)) x = _
    rw [Function.update_of_ne (by omega),Hk _ (Or.inl (by omega)),Hv _ (Or.inl (by omega))]
    exact hKeep hx
  · intro x hx
    change (Function.update ζ lengthCell ((indices keys n).length : ℤ)) x = _
    rw [Function.update_of_ne (by omega),Hk _ (Or.inr (by omega)),Hv _ (Or.inr (by omega))]
    exact H x (Or.inr (by omega))
  · intro x hx
    obtain ⟨hf,hv,hk,hne⟩ := hx
    change (Function.update ζ lengthCell ((indices keys n).length : ℤ)) x = _
    rw [Function.update_of_ne hne,Hk x hk,Hv x hv]
    exact H x hf

end ThreeSum.LightOriginalSurvivorStage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


