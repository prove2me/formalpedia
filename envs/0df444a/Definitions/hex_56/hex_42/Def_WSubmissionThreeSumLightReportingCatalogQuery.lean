-- Prove2me | Definitions.hex_56.hex_42.Def_WSubmissionThreeSumLightReportingCatalogQuery
-- name    : WSubmissionThreeSumLightReportingCatalogQuery
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:17:22.854128+00:00
-- url     : https://prove2.me/theorems/564295ce-7da0-516e-b4d1-cce737c7049f
-- title:
--   W module Submission.ThreeSum.LightReportingCatalogQuery
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_35.hex_0d.Def_WSubmissionThreeSumReportingHostCatalogSelection
import Definitions.hex_16.hex_34.Def_WSubmissionThreeSumReportingHostCatalogIndexCosts
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual indexed suffix-box query with exact original raw-count semantics

The machine recovers the complete-catalog index from the two physical prefix
masks, reads its stored box pointer, and executes the suffix-local sparse
query. The original prefix is used only to state and prove its specification;
neither a catalog position nor a table pointer is supplied to this machine.
-/

namespace ThreeSum.LightReportingCatalogQuery

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixCatalog ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostCatalogSelection

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def body (pLookup pQuery : ℕ) : Stmt :=
  .call pLookup [v 0,v 17,v 15,v 4,v 6,v 19] 20 ;;
  .set 21 (M (v 16 +' v 20)) ;;
  .call pQuery [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 21,v 18,v 19] 0

def program : Program :=
  ReportingHostRelocation.program LightReportingCatalogLookup.program LightReportingSuffixQueryHost.program ++
    [body 3 34]

def time (h J k t : ℕ) : ℕ :=
  LightReportingCatalogLookup.time (width h J) (count h k)+
    LightReportingSuffixQueryHost.time (width h J) (suffixStage J (512*h) k) (residualSize h J k) t+100

theorem program_meets
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase indexBase ptrBase maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hindex : indexBase+count h k ≤ maskBase) (hptr : ptrBase+count h k ≤ maskBase)
    (hboxesEnd : boxBase+count h k*stride (suffixStage J (512*h) k) boxCut ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems (residualSize h J k) t ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hpowSpace : work+(2*width h J+2) ≤ lim.space)
    (hemodSpace : work+(Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h k)+1)+2) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hlookupWord : (LightReportingCatalogLookup.word (width h J) (count h k) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (suffixStage J (512*h) k) (suffixStage J (512*h) k)
      (residualSize h J k) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J k+1) (hboxCut : boxCut ≤ residualSize h J k)
    (hflags : residualSize h J k-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hindexData : ∃ S : List ℤ, Seg μ indexBase S ∧
      S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
      S.Pairwise (· ≤ ·))
    (hptrs : SegN μ ptrBase (List.ofFn fun i : Fin (count h k) =>
      boxBase+i.val*stride (suffixStage J (512*h) k) boxCut))
    (hboxes : ∀ i < count h k, LightBoxStages.StoredThrough μ
      (boxBase+i*stride (suffixStage J (512*h) k) boxCut) boxCut
      (leafWeight (block_fit hk) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
        (suffixStage J (512*h) k) (preL h J k i) (preR h J k i))
      (suffixStage J (512*h) k))
    (hd : depth+2*width h J+12 ≤ lim.depth) :
    Meets lim program 35 depth
      [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),
        suffixStage J (512*h) k,k*(512*h),residualSize h J k,subsetMask (querySet k (outputRows w.2.2)),
        t,baseL,baseR,boxCut,indexBase,ptrBase,count h k,maskBase,work]
      μ (time h J k t)
      (fun r μ' =>
        r = (prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℤ) ∧
        KeptBut μ μ' work maskBase (LightSparseQuery.queryItems (residualSize h J k) t)) := by
  obtain ⟨i,hi,hL,hR⟩ := original_index hk w.2.2 pre hp
  obtain ⟨S,hseg,hperm,hsorted⟩ := hindexData
  have hEnd := selected_box_end hi hboxesEnd
  have hstoredBox := selected_box hk pMod shift B C b c (outputOccurrences w.2.2) w.2.2 pre
    rfl hi hL hR hboxes
  have hreadPtr : μ (ptrBase+i) = (boxBase+i*stride (suffixStage J (512*h) k) boxCut : ℕ) := by
    have hp := hptrs.getElem (i := i) (by simpa only [List.length_ofFn] using hi)
    simpa only [List.getElem_ofFn,Nat.cast_add,Nat.cast_mul] using hp
  apply Meets.of_body (p := 35) (by rfl : program[35]? = some (body 3 34))
  unfold body time
  have hl := ((LightReportingCatalogLookup.program_meets (d := depth+1) (μ := μ)
    (fun j => subsetMask (preL h J k j)) (fun j => subsetMask (preR h J k j)) hi
    hw (hindex.trans (by omega)) hpowSpace hemodSpace hlookupWord
    (ReportingHostPackedCatalog.prefix_count_le_pow hk)
    (fun j _ => (subsetMask_isMask (preL h J k j)).1)
    (fun j _ => (subsetMask_isMask (preR h J k j)).1)
    (ReportingHostPackedCatalog.prefixKey_unique hk) hperm hsorted hseg (by omega)).append
      (LightReportingSuffixQueryHost.program.map
        (ReportingHostRelocation.relocate LightReportingCatalogLookup.program.length))).append [body 3 34]
  rw [hL,hR] at hl
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hl) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> omega)
    on_goal -1 => (rintro index μ₁ ⟨hfound,hkeepLookup⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hread : μ₁ (ptrBase+i) = (boxBase+i*stride (suffixStage J (512*h) k) boxCut : ℕ) :=
    (hkeepLookup _ (by omega)).trans hreadPtr
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (boxBase+i*stride (suffixStage J (512*h) k) boxCut : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfound,hread,LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hfound,hread,LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hfound,hread,LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hsourceL := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro j _ hj; exact hkeepLookup j ((hj.trans_le hdataL).trans_le (by omega)))
  have hsourceR := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro j _ hj; exact hkeepLookup j ((hj.trans_le hdataR).trans_le (by omega)))
  have hlocalBox := ReportingHostQueryBounds.boxStored_of_on hstoredBox
    (by intro j _ hj; exact hkeepLookup j (by omega))
  have hq := (ReportingHostRelocation.meets
    (LightReportingSuffixQueryIndexed.program_meets (depth := depth+1) (μ := μ₁)
      pMod shift A B C a b c w pre hk hp hkey hw hdataL hdataR hEnd hmasks hspace
      hword hvalueWord ht hboxCut hflags hsourceL hsourceR hlocalBox (by omega))
    LightReportingCatalogLookup.program).append [body 3 34]
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hq _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hq) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightReportingCatalogLookup.time,LightReportingSuffixQueryHost.time] <;> omega)
    on_goal -1 => (rintro result μ₂ ⟨hresult,hkeepQuery⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hresult,?_⟩
  intro j hj
  exact (hkeepQuery j hj).trans (hkeepLookup j hj.1)

theorem time_bound {h J k t : ℕ} (hk : k ≤ J) (ht : t ≤ residualSize h J k+1) :
    time h J k t ≤
      20000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) := by
  have hl := ReportingHostCatalogIndexCosts.prefix_lookup_time_le (h := h) hk
  have hq := LightReportingSuffixQueryIndexed.time_bound (h := h) (J := J) (k := k) ht
  have hbase : width h J+1 ≤ (width h J+1)^3 := Nat.le_self_pow (by omega) _
  have hm : (width h J+1)^3 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hpos : 1 ≤ (width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  change LightReportingCatalogLookup.time (width h J) (count h k) ≤ 1000*(width h J+1) at hl
  unfold time
  nlinarith

end ThreeSum.LightReportingCatalogQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


